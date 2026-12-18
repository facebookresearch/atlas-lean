/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Mathlib.Data.Rat.Init
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.PGroup


/-!
# Dyadic counts of leaf-labelled binary phylogenetic networks

Root-preserving automorphisms of a finite reachable digraph with at most two children per
vertex have power-of-two order. Applying this to the stabilizers of leaf relabellings and
summing over their orbits gives the dyadic denominator of a label-closed class.

## Main results

* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.exists_card_div_factorial_eq`:
  the number of leaf-labelled isomorphism classes in a finite class of binary networks closed
  under isomorphisms and leaf relabellings, divided by the factorial of the number of leaves,
  is a natural numerator divided by a power of two.

## Private constructions

* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.rootedAutos`
  the subgroup of graph automorphisms fixing the root.
* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.square_fixes_child`
  the square of an automorphism fixes each child of a fixed vertex with at most two children.
* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.rootedAutos_isPGroup`
  reachability from the root and the two-child bound imply that the subgroup is a 2-group.
* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.network_outDegree_le_two`
  binary network validity gives the two-child bound.
* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.relabel`
  precomposition of the leaf labelling with the inverse of a permutation.
* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.isoSetoid`
  the equivalence relation of root- and label-preserving isomorphisms within the class.
* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.Classes`
  the quotient of the class by that equivalence relation.
* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.classAction`
  leaf-relabelling closure gives a permutation action on the quotient.
* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.stabilizer_isPGroup`
  network validity and leaf-relabelling closure give 2-group stabilizers.
* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.dyadic_card_of_stabilizers`
  a finite group acting on a finite type with 2-group stabilizers gives a dyadic quotient of
  cardinalities.

* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.dyadic_card_of_label_closed`
  the dyadic denominator result using only network validity and leaf-relabelling closure.

## References

* Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
  networks with few reticulation vertices: exact enumeration and corrections", Australasian
  Journal of Combinatorics 81 (2021), 257–282, <https://ajc.maths.uq.edu.au/v81.p257>;
  arXiv:2006.15784, <https://doi.org/10.48550/arXiv.2006.15784>, Appendix, Corollary.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

private def rootedAutos {m : ℕ} (G : Digraph (Fin m)) (r : Fin m) :
    Subgroup (Equiv.Perm (Fin m)) where
  carrier := {e | e r = r ∧ ∀ u v, G.Adj u v ↔ G.Adj (e u) (e v)}
  one_mem' := ⟨rfl, fun _ _ => Iff.rfl⟩
  mul_mem' := by
    rintro e f ⟨he, heG⟩ ⟨hf, hfG⟩
    exact ⟨by simp [Equiv.Perm.mul_apply, he, hf],
      fun u v => (hfG u v).trans (heG (f u) (f v))⟩
  inv_mem' := by
    rintro e ⟨he, heG⟩
    refine ⟨?_, fun u v => ?_⟩
    · exact e.injective (by simpa using he.symm)
    · simpa using (heG (e⁻¹ u) (e⁻¹ v)).symm

private theorem square_fixes_child {m : ℕ} {G : Digraph (Fin m)} {r v w : Fin m}
    (g : rootedAutos G r) (hdeg : Digraph.SecondNeighborhood.outDegree G v ≤ 2)
    (hv : g.val v = v) (hw : G.Adj v w) : (g ^ 2).val w = w := by
  change g.val (g.val w) = w
  by_contra h
  have hw' : G.Adj v (g.val w) := by
    simpa [hv] using (g.property.2 v w).mp hw
  have hw'' : G.Adj v (g.val (g.val w)) := by
    simpa [hv] using (g.property.2 v (g.val w)).mp hw'
  have hne : w ≠ g.val w := by
    intro he
    exact h (by rw [← he, ← he])
  have hne' : g.val w ≠ g.val (g.val w) := fun he => hne (g.val.injective he)
  have hcard : 2 < Digraph.SecondNeighborhood.outDegree G v :=
    (Set.two_lt_ncard_iff (s := {x | G.Adj v x})).mpr ⟨w, g.val w, g.val (g.val w), hw, hw', hw'',
      hne, Ne.symm h, hne'⟩
  exact (Nat.not_lt_of_ge hdeg) hcard

private theorem rootedAutos_isPGroup {m : ℕ} {G : Digraph (Fin m)} {r : Fin m}
    (hreach : ∀ v, Relation.ReflTransGen G.Adj r v)
    (hdeg : ∀ v, Digraph.SecondNeighborhood.outDegree G v ≤ 2) :
    IsPGroup 2 (rootedAutos G r) := by
  classical
  intro g
  have hfix : ∀ v, ∃ k : ℕ, (g ^ 2 ^ k).val v = v := by
    intro v
    induction hreach v with
    | refl => exact ⟨0, by simpa using g.property.1⟩
    | @tail u v _ huv ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, pow_mul]
      exact square_fixes_child (g ^ 2 ^ k) (hdeg u) hk huv
  choose k hk using hfix
  let K := ∑ v : Fin m, k v
  refine ⟨K, Subtype.ext (Equiv.ext fun v => ?_)⟩
  have hle : k v ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have hpow : g ^ 2 ^ K = (g ^ 2 ^ k v) ^ 2 ^ (K - k v) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]
  have hp : ∀ n : ℕ, ((g ^ 2 ^ k v) ^ n).val v = v := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [pow_succ]
        change ((g ^ 2 ^ k v) ^ n).val ((g ^ 2 ^ k v).val v) = v
        rw [hk v, ih]
  exact hp _

private theorem network_outDegree_le_two {m : ℕ} {G : Digraph (Fin m)} {r : Fin m}
    (h : IsNetwork G r) (v : Fin m) : Digraph.SecondNeighborhood.outDegree G v ≤ 2 := by
  by_cases hv : v = r
  · simp [hv, h.2.2.2.1]
  · rcases h.2.2.2.2 v hv with ⟨_, h0 | h2⟩ | ⟨_, h1⟩ <;> omega

private def relabel {m ℓ : ℕ} (π : Equiv.Perm (Fin ℓ)) (p : LeafLabelled m ℓ) :
    LeafLabelled m ℓ :=
  ⟨(p.val.1, p.val.2.1, p.val.2.2 ∘ π.symm),
    p.property.1.comp π.symm.injective, fun v =>
      (p.property.2 v).trans ⟨fun ⟨i, hi⟩ => ⟨π i, by simpa using hi⟩,
        fun ⟨i, hi⟩ => ⟨π.symm i, hi⟩⟩⟩

private def isoSetoid {m ℓ : ℕ} (C : Finset (LeafLabelled m ℓ)) :
    Setoid {p : LeafLabelled m ℓ // p ∈ C} where
  r p q := LeafLabelledIso p.val q.val
  iseqv := by
    refine ⟨fun p => ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩, ?_, ?_⟩
    · rintro p q ⟨e, hr, hl, hG⟩
      refine ⟨e.symm, ?_, fun i => ?_, fun u v => ?_⟩
      · exact e.injective (by simpa using hr.symm)
      · exact e.injective (by simpa using (hl i).symm)
      · simpa using (hG (e.symm u) (e.symm v)).symm
    · rintro p q t ⟨e, hr, hl, hG⟩ ⟨f, hr', hl', hG'⟩
      exact ⟨e.trans f, by simp [hr, hr'], fun i => by simp [hl i, hl' i],
        fun u v => (hG u v).trans (hG' (e u) (e v))⟩

private abbrev Classes {m ℓ : ℕ} (C : Finset (LeafLabelled m ℓ)) := Quotient (isoSetoid C)

@[instance_reducible]
private def classAction {m ℓ : ℕ} (C : Finset (LeafLabelled m ℓ))
    (hclosed : ∀ p ∈ C, ∀ π : Equiv.Perm (Fin ℓ), ∀ q : LeafLabelled m ℓ,
      q.val.1 = p.val.1 → q.val.2.1 = p.val.2.1 → q.val.2.2 = p.val.2.2 ∘ π → q ∈ C) :
    MulAction (Equiv.Perm (Fin ℓ)) (Classes C) where
  smul π := Quotient.map' (fun p =>
    ⟨relabel π p.val, hclosed p.val p.property π.symm (relabel π p.val) rfl rfl rfl⟩) (by
      rintro p q ⟨e, hr, hl, hG⟩
      exact ⟨e, hr, fun i => hl (π.symm i), hG⟩)
  one_smul := by
    intro x
    induction x using Quotient.inductionOn with
    | _ p =>
      apply congrArg Quotient.mk''
      apply Subtype.ext
      apply Subtype.ext
      change (p.val.val.1, p.val.val.2.1, p.val.val.2.2 ∘ (1 : Equiv.Perm (Fin ℓ)).symm) = p.val.val
      simp only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id,
        Prod.eta]
  mul_smul := by
    intro π ρ x
    induction x using Quotient.inductionOn with
    | _ p =>
      apply congrArg Quotient.mk''
      apply Subtype.ext
      apply Subtype.ext
      change (p.val.val.1, p.val.val.2.1, p.val.val.2.2 ∘ ⇑((π * ρ)⁻¹)) =
        (p.val.val.1, p.val.val.2.1, (p.val.val.2.2 ∘ ⇑(ρ⁻¹)) ∘ ⇑(π⁻¹))
      simp [mul_inv_rev, Function.comp_def]

private theorem stabilizer_isPGroup {m ℓ : ℕ} (C : Finset (LeafLabelled m ℓ))
    (hC : ∀ p ∈ C, IsNetwork p.val.1 p.val.2.1)
    (hclosed : ∀ p ∈ C, ∀ π : Equiv.Perm (Fin ℓ), ∀ q : LeafLabelled m ℓ,
      q.val.1 = p.val.1 → q.val.2.1 = p.val.2.1 → q.val.2.2 = p.val.2.2 ∘ π → q ∈ C)
    (x : Classes C) :
    letI := classAction C hclosed
    IsPGroup 2 (MulAction.stabilizer (Equiv.Perm (Fin ℓ)) x) := by
  let := classAction C hclosed
  induction x using Quotient.inductionOn with
  | _ p =>
    intro π
    have heq : π.val • Quotient.mk'' p = (Quotient.mk'' p : Classes C) := π.property
    have hiso := Quotient.exact heq
    change LeafLabelledIso (relabel π.val p.val) p.val at hiso
    obtain ⟨e, hr, hl, hG⟩ := hiso
    let g : rootedAutos p.val.val.1 p.val.val.2.1 := ⟨e, hr, hG⟩
    have hl' (i : Fin ℓ) : g.val (p.val.val.2.2 i) = p.val.val.2.2 (π.val i) := by
      simpa [g, relabel] using hl (π.val i)
    obtain ⟨k, hk⟩ := rootedAutos_isPGroup (hC p.val p.property).2.1
      (network_outDegree_le_two (hC p.val p.property)) g
    have hpowers : ∀ n : ℕ, ∀ i : Fin ℓ,
        (g ^ n).val (p.val.val.2.2 i) = p.val.val.2.2 ((π.val ^ n) i) := by
      intro n
      induction n with
      | zero => intro i; rfl
      | succ n ih =>
        intro i
        rw [pow_succ, pow_succ]
        change (g ^ n).val (g.val (p.val.val.2.2 i)) =
          p.val.val.2.2 ((π.val ^ n) (π.val i))
        rw [hl', ih]
    refine ⟨k, Subtype.ext (Equiv.ext fun i => ?_)⟩
    apply p.val.property.1
    simpa [hk] using (hpowers (2 ^ k) i).symm

private theorem dyadic_card_of_stabilizers (G X : Type*) [Group G] [Finite G] [Finite X]
    [MulAction G X] (h : ∀ x : X, IsPGroup 2 (MulAction.stabilizer G x)) :
    ∃ a j : ℕ, (Nat.card X : ℚ) / (Nat.card G : ℚ) = (a : ℚ) / 2 ^ j := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite X
  let Ω := Quotient (MulAction.orbitRel G X)
  let := Fintype.ofFinite Ω
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he : ∀ ω : Ω, ∃ j : ℕ, Nat.card (MulAction.stabilizer G ω.out) = 2 ^ j :=
    fun ω => (h ω.out).exists_card_eq
  choose j hj using he
  let J := ∑ ω : Ω, j ω
  let a := ∑ ω : Ω, 2 ^ (J - j ω)
  have hjle (ω : Ω) : j ω ≤ J :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ω)
  have hcard : Nat.card X = ∑ ω : Ω, Nat.card (MulAction.orbit G ω.out) := by
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    exact Finset.sum_congr rfl (fun _ _ => (Nat.card_eq_fintype_card).symm)
  have horbit (ω : Ω) : Nat.card (MulAction.orbit G ω.out) * 2 ^ j ω = Nat.card G := by
    rw [← hj ω, ← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G ω.out)
  have hid : Nat.card X * 2 ^ J = Nat.card G * a := by
    change Nat.card X * 2 ^ J = Nat.card G * ∑ ω : Ω, 2 ^ (J - j ω)
    rw [hcard, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    rw [← horbit ω, mul_assoc, ← pow_add, Nat.add_sub_of_le (hjle ω)]
  refine ⟨a, J, ?_⟩
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have htwo : (2 : ℚ) ^ J ≠ 0 := pow_ne_zero _ (by norm_num)
  apply (div_eq_div_iff hG htwo).mpr
  exact_mod_cast (hid.trans (mul_comm _ _))

-- The source assumes isomorphism closure, but this proof does not require it.
private theorem dyadic_card_of_label_closed {m ℓ : ℕ} (C : Finset (LeafLabelled m ℓ))
    (hC : ∀ p ∈ C, IsNetwork p.val.1 p.val.2.1)
    (hclosed : ∀ p ∈ C, ∀ π : Equiv.Perm (Fin ℓ), ∀ q : LeafLabelled m ℓ,
      q.val.1 = p.val.1 → q.val.2.1 = p.val.2.1 → q.val.2.2 = p.val.2.2 ∘ π → q ∈ C) :
    ∃ (a j : ℕ),
      (Nat.card (Quot fun x y : {p : LeafLabelled m ℓ // p ∈ C} =>
          LeafLabelledIso x.val y.val) : ℚ) / (ℓ.factorial : ℚ) = (a : ℚ) / 2 ^ j := by
  let := classAction C hclosed
  obtain ⟨a, j, hj⟩ := dyadic_card_of_stabilizers (Equiv.Perm (Fin ℓ)) (Classes C)
    (stabilizer_isPGroup C hC hclosed)
  refine ⟨a, j, ?_⟩
  change (Nat.card (Classes C) : ℚ) / (ℓ.factorial : ℚ) = (a : ℚ) / 2 ^ j
  simpa only [Nat.card_perm, Nat.card_fin] using hj

/-- **Counts of a label-closed class have a power of two as denominator** (Fuchs, Gittenberger
and Mansouri, Appendix, Corollary). Fix natural numbers $m$ and $\ell$. Let $\mathcal C$ be a
finite set of binary phylogenetic network presentations on `Fin m` whose leaves are labelled
bijectively by `Fin ℓ`. Assume it is closed under permuting the leaf labels and under
isomorphisms preserving the root and every leaf label. Then the number of its isomorphism
classes divided by $\ell!$ is a fraction whose denominator is a power of two.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Appendix, Corollary. -/
public theorem exists_card_div_factorial_eq {m ℓ : ℕ} (C : Finset (LeafLabelled m ℓ))
    (hC : ∀ p ∈ C, IsNetwork p.val.1 p.val.2.1)
    (hiso : ∀ p ∈ C, ∀ q : LeafLabelled m ℓ, LeafLabelledIso p q → q ∈ C)
    (hclosed : ∀ p ∈ C, ∀ π : Equiv.Perm (Fin ℓ), ∀ q : LeafLabelled m ℓ,
      q.val.1 = p.val.1 → q.val.2.1 = p.val.2.1 → q.val.2.2 = p.val.2.2 ∘ π → q ∈ C) :
    ∃ (a j : ℕ),
      (Nat.card (Quot fun x y : {p : LeafLabelled m ℓ // p ∈ C} =>
          LeafLabelledIso x.val y.val) : ℚ) / (ℓ.factorial : ℚ) = (a : ℚ) / 2 ^ j := by
  have _ := hiso
  exact dyadic_card_of_label_closed C hC hclosed

end WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted
