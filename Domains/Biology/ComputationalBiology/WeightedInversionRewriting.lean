/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.Rewriting.KnuthBendix
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Confluent rewriting systems compute weighted inversion distance

A chromosome with `n` regions is a permutation of the positions `Fin n`, and a rearrangement,
such as an inversion, is a permutation of positions. Rearrangements compose from left to right:
the product `s₁ s₂ ⋯ sₜ` applies `s₁` first. In Mathlib's convention for `Equiv.Perm`, where
`σ * τ` applies `τ` first, that product is `sₜ * ⋯ * s₁` (`ltrProduct`), and the product
`π₂ π₁⁻¹` of two genomes is `π₁⁻¹ * π₂`. Applying `t₁`, then `t₂`, …, then `tₖ` to a genome
`π₁` gives `π₁ * t₁ * ⋯ * tₖ`, so these rearrangements lead from `π₁` to `π₂` exactly when the
word `tₖ ⋯ t₁` has product `π₂ π₁⁻¹`.

A weighted inversion system is a finite set `S` of rearrangements, closed under inverses, that
generates the group `G = Subgroup.closure S`, with positive weights `ω : S → ℝ`. The weighted
length of `g` (`weightedLength`) is the infimum of the total weights of the words over `S`
whose product is `g`, and the weighted distance between genomes `π₁` and `π₂`
(`weightedDistance`) is the weighted length of `π₂ π₁⁻¹`.

`confluent_rewriting_computes_weighted_inversion_distance` collects the path-deformation
method of Bhatia et al.: the weighted lexicographic order on words is a reduction order, the
critical-pair lemma, and the outcome of a Knuth–Bendix completion run that stops. The string
rewriting theory behind it is in `CSLibExt.Foundations.Semantics.Rewriting.KnuthBendix`.

Two points of the statement are sharper than the source's Section 5. The critical pairs include
those of a left side lying strictly inside another, with letters on both sides. The source's
Definition 5.5 allows a left side that is a prefix or a suffix of another but leaves these out,
and without them its Theorem 5.6 fails. The relations to complete present `G` as a monoid on
`S`: the relators of a group presentation are completed together with `s s⁻¹ = 1` for each
letter `s`.

A run of Knuth–Bendix completion is a sequence of `KnuthBendixStep`s. Each step takes a critical
pair whose two words have no common reduct and adds a rule between reducts of those words,
oriented by the order; no rule is ever removed or simplified, as interreduction would.

## References

* S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, *A
  path-deformation framework for determining weighted genome rearrangement distance*,
  arXiv:2008.05560 (2020), Definition 2.1 and Section 5.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.WeightedInversionRewriting

open Cslib.StringRewriting Relation

variable {n : ℕ}

-- The product `s₁ s₂ ⋯ sₜ` of a word of rearrangements, composed from left to right (`s₁` acts
-- first), which is `sₜ * ⋯ * s₁` in Mathlib's convention for `Equiv.Perm`.
def ltrProduct (S : Finset (Equiv.Perm (Fin n))) (w : List S) : Equiv.Perm (Fin n) :=
  (w.map Subtype.val).reverse.prod

/-- **Weighted length in a weighted inversion system.** For a finite set `S` of rearrangements
of `n` positions and weights `ω : S → ℝ`, the weighted length of a rearrangement `g` is the
infimum of the total weights `ω s₁ + ⋯ + ω sₜ` of the words `s₁ ⋯ sₜ` over `S` whose product,
composed from left to right, is `g`. The infimum is `sInf` in `ℝ`: it is `0` when no word over `S`
has product `g`, or when the total weights of such words are unbounded below, as they are when
some weight is negative.

Source: S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, "A
path-deformation framework for determining weighted genome rearrangement distance",
arXiv:2008.05560 (2020), Definition 2.1, for positive
weights. -/
noncomputable def weightedLength (S : Finset (Equiv.Perm (Fin n))) (ω : S → ℝ)
    (g : Equiv.Perm (Fin n)) : ℝ :=
  sInf {x | ∃ w : List S, ltrProduct S w = g ∧ (w.map ω).sum = x}

/-- **Weighted rearrangement distance in a weighted inversion system.** For a finite set `S` of
rearrangements of `n` positions with weights `ω : S → ℝ`, the weighted distance between genomes
`π₁` and `π₂` is the weighted length of `π₂ π₁⁻¹` composed from left to right, that is of
`π₁⁻¹ * π₂` in Mathlib's convention for `Equiv.Perm`. Through the weighted length it is `0` when
no word over `S` has that product, or when the total weights of such words are unbounded below,
as they are when some weight is negative.

Source: S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, "A
path-deformation framework for determining weighted genome rearrangement distance",
arXiv:2008.05560 (2020), Section 2, where the distance
between genomes `π₁` and `π₂` is the length of `π₂ π₁⁻¹`, and Definition 2.1. -/
noncomputable def weightedDistance (S : Finset (Equiv.Perm (Fin n))) (ω : S → ℝ)
    (π₁ π₂ : Equiv.Perm (Fin n)) : ℝ :=
  weightedLength S ω (π₁⁻¹ * π₂)

theorem ltrProduct_append (S : Finset (Equiv.Perm (Fin n))) (u v : List S) :
    ltrProduct S (u ++ v) = ltrProduct S v * ltrProduct S u := by
  simp [ltrProduct]

-- Every element of the group generated by an inverse-closed set `S` is the product of a word
-- over `S`.
theorem exists_ltrProduct_eq (S : Finset (Equiv.Perm (Fin n))) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ Subgroup.closure (S : Set (Equiv.Perm (Fin n)))) :
    ∃ w : List S, ltrProduct S w = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[⟨x, hx⟩], by simp [ltrProduct]⟩
  | one => exact ⟨[], by simp [ltrProduct]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨v ++ u, ltrProduct_append S v u⟩
  | inv x _ hx =>
    obtain ⟨u, rfl⟩ := hx
    refine ⟨(u.map fun s => ⟨s.1⁻¹, hS s.1 s.2⟩).reverse, ?_⟩
    simp [ltrProduct, List.prod_inv_reverse, Function.comp_def]

/-- **Confluent rewriting systems compute weighted inversion distance.** Let `S` be a finite set
of rearrangements of `n` positions, closed under inverses, that generates the group
`G = Subgroup.closure S`, with positive weights `ω : S → ℝ`, and let `prec` be a strict total
order on `S`. Compare words over `S` by the weighted lexicographic order `WeightedLexGT ω prec`:
by total weight, and words of equal weight by `prec` at the first position where they differ.

1. This order is a reduction order: a strict total order on words, compatible with
   concatenation (`u > v` implies `a u b > a v b`), and well-founded. So every rewriting system
   whose rules `l → r` satisfy `l > r` terminates.
2. A terminating rewriting system is confluent if and only if the two words of each of its
   critical pairs have a common reduct; the critical pairs come from a nonempty suffix of a left
   side that is a prefix of another left side, and from a left side inside another.
3. Let `E` be a finite set of relations that presents `G` as a monoid on `S`: two words are
   equivalent modulo `E` exactly when their products, composed from left to right, are equal.
   A run of Knuth–Bendix completion is a sequence of steps, each of which takes a critical pair
   whose two words have no common reduct and adds a rule between reducts of those words,
   oriented by the order (`KnuthBendixStep`; no rule is removed or simplified). A run that
   starts from the relations of `E` oriented by the order and stops, as no step applies,
   yields a finite, confluent, terminating rewriting system `R`. For each `g` in `G`,
   every word with product `g` reduces by `R` to one irreducible word with product `g`, which is
   less than every other word with product `g`; its total weight is the weighted length of `g`,
   which is the least total weight of a word with product `g`. So for genomes `π₁` and `π₂`,
   rewriting a word with product `π₂ π₁⁻¹` (`π₁⁻¹ * π₂` in Mathlib's convention) by `R` until
   it is irreducible gives a word with that product and least total weight, the weighted
   distance from `π₁` to `π₂`.

Source: S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, "A
path-deformation framework for determining weighted genome rearrangement distance",
arXiv:2008.05560 (2020), Definition 2.1 and Section 5
(Definitions 5.1–5.5, Proposition 5.4, Theorem 5.6), which the statement here corrects in two
points: their Definition 5.5 omits the critical pairs of a left side lying strictly inside
another, with letters on both sides, without which their Theorem 5.6 fails; and the relators of
a group presentation are completed together with `s s⁻¹ = 1` for each letter `s`, so that the
relations present `G` as a monoid on `S`.

Source: R. V. Book and F. Otto, *String-Rewriting Systems*, Springer, 1993, §2.3 "Testing for
Local Confluence", pp. 50–52, and §2.4 "The Knuth–Bendix Completion Procedure", pp. 52–57. -/
theorem confluent_rewriting_computes_weighted_inversion_distance
    (S : Finset (Equiv.Perm (Fin n))) (hS : ∀ s ∈ S, s⁻¹ ∈ S) (ω : S → ℝ) (hω : ∀ s, 0 < ω s)
    (prec : S → S → Prop) [IsStrictTotalOrder S prec] :
    (IsStrictTotalOrder (List S) (WeightedLexGT ω prec) ∧
      (∀ u v a b : List S, WeightedLexGT ω prec u v →
        WeightedLexGT ω prec (a ++ u ++ b) (a ++ v ++ b)) ∧
      WellFounded (Function.swap (WeightedLexGT ω prec)) ∧
      ∀ R : Set (List S × List S), (∀ l r, (l, r) ∈ R → WeightedLexGT ω prec l r) →
        Terminating (Step R)) ∧
    (∀ R : Set (List S × List S), Terminating (Step R) →
      (Confluent (Step R) ↔ ∀ p q, CriticalPair R p q → Join (ReflTransGen (Step R)) p q)) ∧
    ∀ E : Set (List S × List S), E.Finite →
      (∀ u v, EqvGen (Step E) u v ↔ ltrProduct S u = ltrProduct S v) →
      ∀ R, ReflTransGen (KnuthBendixStep (WeightedLexGT ω prec))
          (orient (WeightedLexGT ω prec) E) R →
        (∀ R', ¬ KnuthBendixStep (WeightedLexGT ω prec) R R') →
        R.Finite ∧ Confluent (Step R) ∧ Terminating (Step R) ∧
        (∀ g ∈ Subgroup.closure (S : Set (Equiv.Perm (Fin n))), ∃ nf : List S,
          ltrProduct S nf = g ∧ Normal (Step R) nf ∧
          (∀ w, ltrProduct S w = g → ReflTransGen (Step R) w nf) ∧
          (∀ w, ltrProduct S w = g → w ≠ nf → WeightedLexGT ω prec w nf) ∧
          (nf.map ω).sum = weightedLength S ω g ∧
          IsLeast {x | ∃ w : List S, ltrProduct S w = g ∧ (w.map ω).sum = x}
            (weightedLength S ω g)) ∧
        ∀ (π₁ π₂ : Equiv.Perm (Fin n)) (w v : List S), ltrProduct S w = π₁⁻¹ * π₂ →
          ReflTransGen (Step R) w v → Normal (Step R) v →
          ltrProduct S v = π₁⁻¹ * π₂ ∧ (v.map ω).sum = weightedDistance S ω π₁ π₂ ∧
          ∀ u : List S, ltrProduct S u = π₁⁻¹ * π₂ → (v.map ω).sum ≤ (u.map ω).sum := by
  refine ⟨⟨weightedLexGT_isStrictTotalOrder hω, fun u v a b h => h.append a b,
    weightedLexGT_wellFounded hω, fun R hR => terminating_of_forall_weightedLexGT hω hR⟩,
    fun R ht => confluent_iff_criticalPair_join ht, ?_⟩
  intro E hE hpres R hrun hstop
  obtain ⟨hfin, hdec, ht, hc, heq⟩ := knuthBendix_complete hω hE hrun hstop
  have hΓ : ∀ u v, EqvGen (Step R) u v ↔ ltrProduct S u = ltrProduct S v :=
    fun u v => (heq u v).trans (hpres u v)
  -- The normal form of each word, with its properties.
  have hnf : ∀ w : List S, ∃ nf : List S, ltrProduct S nf = ltrProduct S w ∧
      Normal (Step R) nf ∧
      (∀ u, ltrProduct S u = ltrProduct S w → ReflTransGen (Step R) u nf) ∧
      (∀ u, ltrProduct S u = ltrProduct S w → u ≠ nf → WeightedLexGT ω prec u nf) ∧
      (nf.map ω).sum = weightedLength S ω (ltrProduct S w) ∧
      IsLeast {x | ∃ u : List S, ltrProduct S u = ltrProduct S w ∧ (u.map ω).sum = x}
        (weightedLength S ω (ltrProduct S w)) := by
    intro w
    obtain ⟨nf, h₁, h₂, h₃, h₄, h₅⟩ := exists_normalForm_isLeast hω hdec ht hc (ltrProduct S) hΓ w
    have hℓ : weightedLength S ω (ltrProduct S w) = (nf.map ω).sum := h₅.csInf_eq
    exact ⟨nf, h₁, h₂, h₃, h₄, hℓ.symm, hℓ ▸ h₅⟩
  refine ⟨hfin, hc, ht, fun g hg => ?_, fun π₁ π₂ w v hw hwv hv => ?_⟩
  · obtain ⟨w, rfl⟩ := exists_ltrProduct_eq S hS hg
    exact hnf w
  · obtain ⟨nf, h₁, h₂, h₃, -, h₅, h₆⟩ := hnf w
    have hvw : ltrProduct S v = ltrProduct S w := ((hΓ w v).1 hwv.to_eqvGen).symm
    obtain rfl : v = nf := hv.reflTransGen_eq (h₃ v hvw)
    refine ⟨hvw.trans hw, ?_, fun u hu => ?_⟩
    · rw [h₅, weightedDistance, hw]
    · rw [h₅]
      exact h₆.2 ⟨u, hu.trans hw.symm, rfl⟩

end Domains.Biology.ComputationalBiology.WeightedInversionRewriting
