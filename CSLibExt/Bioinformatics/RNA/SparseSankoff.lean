/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.Zuker
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-!
# Ensemble-sparsified Sankoff alignment (SPARSE)

Will, Otto, Miladi, Möhl and Backofen align two RNA sequences `A` and `B` (lengths `n` and `m`)
and fold them together, Sankoff style, at the cost of plain sequence alignment. Positions are
`0`-based and base pairs are pairs `(i, j)` of positions; secondary structures are
`Nussinov.IsStructure`. The external loop is closed by a pseudo pair, written `none` for the
closing pair `c : Option (ℕ × ℕ)`.

* `InLoop P c k`: `c` closes the loop of position `k` in `P` (`c` is the parent of `k`);
  `Unpaired P k`: `k` is an end of no pair of `P`. For a pair `q ∈ P`, `InLoop P c q.1` says
  that `q` is directly enclosed by `c`, which is the loop decomposition `Zuker.branches` and
  `Zuker.exteriorBranches` of the Zuker module (`inLoop_fst_iff_mem_branches`).
* `Ensemble pair m s 𝕜`: a structure ensemble of `s`, nonnegative weights on finitely many
  secondary structures, with probabilities `prob`. The Boltzmann ensemble of a loop energy model
  (`boltzmann`, with `Zuker.freeEnergy`) and the product-weight ensemble of the McCaskill module
  (`ofWeight`) are instances. The ensemble probabilities of Section 3.3 are `pairProb a`
  (`Pr[a | A]`), `unpairedProb c k` (`c` closes a loop of the structure and `k` is unpaired in
  it) and `innerProb c q` (`c` closes a loop of the structure and the pair `q` lies directly in
  it).
* For thresholds `θ₁ θ₂ θ₃`, `candidates θ₁` is the candidate set `P` of pairs `a` with
  `Pr[a | A] ≥ θ₁`; `IsRepresented θ₁ θ₂ θ₃ a i` is Definition 3 (position `i` of the loop
  closed by `a` is unpaired there with probability `≥ θ₂`, or ends a candidate pair lying there
  with probability `≥ θ₃`); `representedSet` collects these positions.
* `IsAlignment`, `IsTriple` (Definition 1, Sankoff's dependencies between alignment and
  structures) and `IsSparse` (Definition 2, conditions (C1)–(C3)).
* `loopTable γ diag pg`: the dynamic programming matrix `M^{ab}` of one pair of loops, indexed
  by offsets `x = i - a.1` and `y = k - b.1`, with a gap score `γ` per inserted or deleted base,
  a base-match case `diag` and base-pair-match cases `pg` that a caller enables or disables;
  `sparseLoopTable` enables them as the sparsified recursion does, by (C2) and by (C1) and (C3).
* `entryCount` and `caseCount`: the number of matrix entries SPARSE stores and the number of
  recursion cases it evaluates to fill them.

## Main results

* `ScoreModel`, `tripleScore`, `IsBestSparse`: the lightweight score of Equation (1) and the target
  of maximizing it over all sparse structure-alignment triples.
* `SatisfiesRecurrence`: the SPARSE `D`, internal `M`, `I_A`, and `I_B` recurrences, with
  (C2)/(C3) enforced by shared predicates and unreachable insertion states represented by `⊥`;
  `externalLoopTable` gives the external-loop matrix.
* `card_represented_mul_le_one` (proof of Theorem 1): for each position `i`, the number of
  candidate pairs for which `i` is represented, times `min θ₂ θ₃`, is at most `1`, because the
  events "`i` is unpaired in the loop closed by `c`" and "`i` ends a pair lying in the loop closed
  by `c`" are disjoint over `c` (`sum_loopProb_le_one`).
* `card_filter_fst_mul_le_one`, `card_endsAt_mul_le_one`, `card_candidates_mul_le`
  (Section 3.3.3): the number of candidate pairs starting at a position, and the number ending at
  a position, times `θ₁`, are at most `1`; the number of all candidate pairs, times `θ₁`, is at
  most `n`.
* `sum_card_representedSet_mul_le`: the total number of represented positions of the candidates
  of `A`, times `min θ₂ θ₃`, is at most `n`.
* `entryCount_mul_le`, `caseCount_mul_le` (the complexity half of Theorem 1): for thresholds in
  `[0, 1]`, the number of entries SPARSE stores, times `θ₁² min(θ₂, θ₃)²`, is at most `5 n m`, and
  the number of recursion cases it evaluates, times the same factor, is at most `15 n m`; so for
  fixed thresholds in `(0, 1]` it runs in `O(n m)` time and space.
* `loopTable_eq_predecessor`, `sparseLoopTable_eq_predecessor` (Lemma 1): if the base-match and
  base-pair-match cases are disabled at unrepresented positions, every entry equals the entry at
  the predecessors plus the gaps, `M(x, y) = M(x*, y*) + (x - x*) γ + (y - y*) γ`, for every gap
  score `γ`; so the unrepresented entries need not be stored.
* `IsSparse.subset_candidates`, `IsSparse.isRepresented_of_mem`,
  `IsSparse.isRepresented_snd_left`, `IsSparse.isRepresented_snd_right`: a sparse triple uses
  only candidate pairs, matches unpaired internal bases only at represented positions of their
  loops, and every internal pair ends at a represented position of its loop.

## Scope

Formalized: the model (Definitions 1–3 and the ensemble probabilities), the lightweight score of
Equation (1), the sparsified loop recurrence (including the external loop), the counting argument of
Theorem 1, and Lemma 1. Deferred in `WantedExt`: constructing the timed dynamic program and proving
that its recovered result has the external-loop optimum over all sparse triples while its charged
stored entries and recursion cases are exactly the proved counts. Not formalized: affine gap costs,
the variant of Section 3.3.4, the computation of the ensemble probabilities, and multiple alignment.
`caseCount` counts recursion cases at stored entries, one unit each, as the source's analysis does;
reading an unrepresented entry through Lemma 1 is not costed. The predecessor of a position with no
represented position before it is the loop boundary (offset `0`).

## References

* S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, *SPARSE: quadratic time simultaneous
  alignment and folding of RNAs without sequence-based heuristics*, Bioinformatics 31(15)
  (2015), doi:10.1093/bioinformatics/btv185: Section 2, Definition 1, Section 3.3 (ensemble
  probabilities, Definitions 2 and 3, Lemma 1, Theorem 1) and Appendix (proof of Lemma 1).
* D. Sankoff, *Simultaneous solution of the RNA folding, alignment and protosequence problems*,
  SIAM J. Appl. Math. 45 (1985), 810–825.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.SparseSankoff

open Finset
open Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.RNA.Zuker

/-! ### Loops -/

/-- **Unpaired position.** Position `k` is an end of no base pair of `P`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 2 ("RNAs"). -/
def Unpaired (P : Finset (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∀ p ∈ P, p.1 ≠ k ∧ p.2 ≠ k

/-- `Unpaired` is decidable. -/
instance (P : Finset (ℕ × ℕ)) (k : ℕ) : Decidable (Unpaired P k) := by
  unfold Unpaired; infer_instance

/-- **Closing pair of the loop of a position.** `InLoop P c k` says that `c` is the parent of
position `k` in `P`, i.e. `k` lies in the loop closed by `c`. For `c = some p`, the pair `p ∈ P`
strictly contains `k` and no pair `q ∈ P` lies strictly between them, `p.1 < q.1 < k < q.2 < p.2`.
For `c = none`, the pseudo pair closing the external loop, no pair of `P` strictly contains `k`. For
a pair `q ∈ P`, `InLoop P c q.1` says that `q` lies directly in the loop closed by `c` (the parent
of a pair is the parent of its left end).

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 2 ("RNAs" and "Loops"). -/
def InLoop (P : Finset (ℕ × ℕ)) : Option (ℕ × ℕ) → ℕ → Prop
  | none, k => ∀ q ∈ P, ¬ (q.1 < k ∧ k < q.2)
  | some p, k => p ∈ P ∧ p.1 < k ∧ k < p.2 ∧
      ∀ q ∈ P, ¬ (p.1 < q.1 ∧ q.1 < k ∧ k < q.2 ∧ q.2 < p.2)

/-- `InLoop` is decidable. -/
instance (P : Finset (ℕ × ℕ)) (c : Option (ℕ × ℕ)) (k : ℕ) : Decidable (InLoop P c k) := by
  cases c <;> unfold InLoop <;> infer_instance

section Structures

variable {B : Type*} {pair : B → B → Prop} {m : ℕ} {s : List B} {P : Finset (ℕ × ℕ)}

/-- **Unique parent.** In a secondary structure every position has at most one parent: the closing
pair of its loop, or the pseudo pair, is unique.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 2 ("Loops"). -/
theorem InLoop.unique (hP : IsStructure pair m s P) {c c' : Option (ℕ × ℕ)} {k : ℕ}
    (h : InLoop P c k) (h' : InLoop P c' k) : c = c' := by
  rcases c with _ | p <;> rcases c' with _ | p'
  · rfl
  · exact absurd ⟨h'.2.1, h'.2.2.1⟩ (h p' h'.1)
  · exact absurd ⟨h.2.1, h.2.2.1⟩ (h' p h.1)
  · obtain ⟨hp, h1, h2, h3⟩ := h
    obtain ⟨hp', h1', h2', h3'⟩ := h'
    by_contra hne
    have hne' : p ≠ p' := fun e => hne (by rw [e])
    have hd := hP.disjoint p hp p' hp' hne'
    have hc := hP.noncrossing p hp p' hp'
    have hc' := hP.noncrossing p' hp' p hp
    have h4 := h3 p' hp'
    have h4' := h3' p hp
    omega

/-- **Inner pairs are branches.** In a secondary structure `P`, a pair `q ∈ P` lies directly in the
loop closed by `p ∈ P` exactly when `q` is a branch of `p` in the loop decomposition of the Zuker
module (`Zuker.branches`).

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 2 ("Loops"). -/
theorem inLoop_fst_iff_mem_branches (hP : IsStructure pair m s P) {p q : ℕ × ℕ} (hp : p ∈ P)
    (hq : q ∈ P) : InLoop P (some p) q.1 ↔ q ∈ branches P p := by
  have hql := hP.loop q hq
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    have hne : q ≠ p := by rintro rfl; omega
    have hd := hP.disjoint q hq p hp hne
    have hc := hP.noncrossing p hp q hq
    have hc' := hP.noncrossing q hq p hp
    refine mem_filter.mpr ⟨hq, ⟨h1, by omega⟩, fun r hr hpr hrq => ?_⟩
    unfold Encloses at hpr hrq
    exact h3 r hr ⟨hpr.1, hrq.1, by omega, hpr.2⟩
  · intro h
    obtain ⟨-, ⟨h1, h2⟩, h3⟩ := mem_filter.mp h
    refine ⟨hp, h1, by omega, fun r hr ⟨r1, r2, r3, r4⟩ => ?_⟩
    have hne : r ≠ q := by rintro rfl; omega
    have hd := hP.disjoint r hr q hq hne
    have hc := hP.noncrossing r hr q hq
    exact h3 r hr ⟨r1, r4⟩ ⟨r2, by omega⟩

/-- **External pairs are exterior branches.** In a secondary structure `P`, a pair `q ∈ P` lies in
the external loop exactly when it is an exterior branch (`Zuker.exteriorBranches`).

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 2 ("Loops"). -/
theorem inLoop_none_fst_iff_mem_exteriorBranches (hP : IsStructure pair m s P) {q : ℕ × ℕ}
    (hq : q ∈ P) : InLoop P none q.1 ↔ q ∈ exteriorBranches P := by
  have hql := hP.loop q hq
  constructor
  · intro h
    refine mem_filter.mpr ⟨hq, fun r hr hrq => ?_⟩
    unfold Encloses at hrq
    exact h r hr ⟨hrq.1, by omega⟩
  · intro h r hr hrq
    have hne : r ≠ q := by rintro rfl; omega
    have hd := hP.disjoint r hr q hq hne
    have hc := hP.noncrossing r hr q hq
    exact (mem_filter.mp h).2 r hr ⟨hrq.1, by omega⟩

end Structures

/-! ### Structure ensembles and their probabilities -/

/-- **Structure ensemble.** A finite ensemble of secondary structures of `s` (minimum hairpin `m`,
complementarity `pair`) with nonnegative weights in a linearly ordered field `𝕜`: the structure
`P ∈ support` has probability `weight P / ∑ Q ∈ support, weight Q`. The Boltzmann ensemble of a loop
energy model is `boltzmann`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3 (the Boltzmann-distributed structure ensemble of a
sequence). -/
structure Ensemble {B : Type*} (pair : B → B → Prop) (m : ℕ) (s : List B) (𝕜 : Type*)
    [Field 𝕜] [LinearOrder 𝕜] where
  /-- The structures of the ensemble. -/
  support : Finset (Finset (ℕ × ℕ))
  /-- The weight of a structure. -/
  weight : Finset (ℕ × ℕ) → 𝕜
  /-- Every structure of the ensemble is a secondary structure of `s`. -/
  isStructure : ∀ P ∈ support, IsStructure pair m s P
  /-- Weights are nonnegative on the support: `0 ≤ weight P` for every `P ∈ support`. -/
  weight_nonneg : ∀ P ∈ support, 0 ≤ weight P

namespace Ensemble

variable {B : Type*} {pair : B → B → Prop} {m : ℕ} {s : List B}
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable (E : Ensemble pair m s 𝕜)

/-- **Probability of an event.** The probability `Pr[e]` that a structure of the ensemble satisfies
`e`: the weight of the structures of the support satisfying `e` divided by the total weight (`0`
when the total weight is `0`).

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3. -/
def prob (e : Finset (ℕ × ℕ) → Prop) [DecidablePred e] : 𝕜 :=
  (∑ P ∈ E.support with e P, E.weight P) / ∑ P ∈ E.support, E.weight P

/-- **Probabilities are nonnegative.** -/
theorem prob_nonneg (e : Finset (ℕ × ℕ) → Prop) [DecidablePred e] : 0 ≤ E.prob e :=
  div_nonneg (sum_nonneg fun P hP => E.weight_nonneg P (mem_filter.mp hP).1)
    (sum_nonneg fun P hP => E.weight_nonneg P hP)

/-- **Disjoint events.** If no structure of the ensemble satisfies two different events of the
families `e` (indexed by `X`) and `f` (indexed by `Y`), nor one of each, the probabilities of all
these events sum to at most `1`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, proof of Theorem 1 ("a sum of probabilities of disjoint events").
-/
theorem sum_prob_add_sum_prob_le_one {ι κ : Type*} (X : Finset ι) (Y : Finset κ)
    (e : ι → Finset (ℕ × ℕ) → Prop) (f : κ → Finset (ℕ × ℕ) → Prop)
    [∀ x, DecidablePred (e x)] [∀ y, DecidablePred (f y)]
    (he : ∀ P ∈ E.support, ∀ x ∈ X, ∀ x' ∈ X, e x P → e x' P → x = x')
    (hf : ∀ P ∈ E.support, ∀ y ∈ Y, ∀ y' ∈ Y, f y P → f y' P → y = y')
    (hef : ∀ P ∈ E.support, ∀ x ∈ X, ∀ y ∈ Y, e x P → f y P → False) :
    ∑ x ∈ X, E.prob (e x) + ∑ y ∈ Y, E.prob (f y) ≤ 1 := by
  unfold prob
  rw [← sum_div, ← sum_div, ← add_div]
  apply div_le_one_of_le₀ _ (sum_nonneg fun P hP => E.weight_nonneg P hP)
  have hX : ∑ x ∈ X, ∑ P ∈ E.support with e x P, E.weight P =
      ∑ P ∈ E.support, ((X.filter fun x => e x P).card : 𝕜) * E.weight P := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun P _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hY : ∑ y ∈ Y, ∑ P ∈ E.support with f y P, E.weight P =
      ∑ P ∈ E.support, ((Y.filter fun y => f y P).card : 𝕜) * E.weight P := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun P _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hX, hY, ← sum_add_distrib]
  refine sum_le_sum fun P hP => ?_
  rw [← add_mul]
  refine mul_le_of_le_one_left (E.weight_nonneg P hP) ?_
  have hcX : (X.filter fun x => e x P).card ≤ 1 := card_le_one.mpr fun x hx x' hx' =>
    he P hP x (mem_filter.mp hx).1 x' (mem_filter.mp hx').1 (mem_filter.mp hx).2
      (mem_filter.mp hx').2
  have hcY : (Y.filter fun y => f y P).card ≤ 1 := card_le_one.mpr fun y hy y' hy' =>
    hf P hP y (mem_filter.mp hy).1 y' (mem_filter.mp hy').1 (mem_filter.mp hy).2
      (mem_filter.mp hy').2
  have hc : (X.filter fun x => e x P).card + (Y.filter fun y => f y P).card ≤ 1 := by
    rcases Nat.eq_zero_or_pos (X.filter fun x => e x P).card with h0 | h0
    · omega
    · obtain ⟨x, hx⟩ := card_pos.mp h0
      have hY0 : (Y.filter fun y => f y P) = ∅ := filter_eq_empty_iff.mpr fun y hy hfy =>
        hef P hP x (mem_filter.mp hx).1 y hy (mem_filter.mp hx).2 hfy
      rw [hY0, card_empty]
      omega
  exact_mod_cast hc

/-- **Pairwise exclusive events.** If no structure of the ensemble satisfies two different events of
the family `e`, their probabilities sum to at most `1`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, proof of Theorem 1. -/
theorem sum_prob_le_one {ι : Type*} (X : Finset ι) (e : ι → Finset (ℕ × ℕ) → Prop)
    [∀ x, DecidablePred (e x)]
    (he : ∀ P ∈ E.support, ∀ x ∈ X, ∀ x' ∈ X, e x P → e x' P → x = x') :
    ∑ x ∈ X, E.prob (e x) ≤ 1 := by
  have h := E.sum_prob_add_sum_prob_le_one X (∅ : Finset Unit) e (fun _ _ => False) he
    (by simp) (by simp)
  simpa using h

/-- **Base-pair probability.** `pairProb a = Pr[a | A]`, the probability that a structure of the
ensemble contains the pair `a`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3. -/
def pairProb (a : ℕ × ℕ) : 𝕜 := E.prob fun P => a ∈ P

/-- **Probability of an unpaired base in a loop.** `unpairedProb c k = Pr[k ∈ loop(c) | A]`, the
joint probability that `c` is a pair of the structure (or the pseudo pair, `c = none`) and `k` is
unpaired in the loop closed by `c`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3. -/
def unpairedProb (c : Option (ℕ × ℕ)) (k : ℕ) : 𝕜 := E.prob fun P => Unpaired P k ∧ InLoop P c k

/-- **Probability of a pair in a loop.** `innerProb c q = Pr[q ∈ loop(c) | A]`, the joint
probability that `c` is a pair of the structure (or the pseudo pair, `c = none`) and `q` is a pair
of the structure lying directly in the loop closed by `c`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3. -/
def innerProb (c : Option (ℕ × ℕ)) (q : ℕ × ℕ) : 𝕜 := E.prob fun P => q ∈ P ∧ InLoop P c q.1

/-- **Base-pair probabilities are nonnegative.** -/
theorem pairProb_nonneg (a : ℕ × ℕ) : 0 ≤ E.pairProb a := E.prob_nonneg _

/-- **Unpaired-in-loop probabilities are nonnegative.** -/
theorem unpairedProb_nonneg (c : Option (ℕ × ℕ)) (k : ℕ) : 0 ≤ E.unpairedProb c k :=
  E.prob_nonneg _

/-- **Pair-in-loop probabilities are nonnegative.** -/
theorem innerProb_nonneg (c : Option (ℕ × ℕ)) (q : ℕ × ℕ) : 0 ≤ E.innerProb c q :=
  E.prob_nonneg _

/-- **Pairs with a common left end.** Each base pairs at most once, so the probabilities of pairs
that all start at position `i` sum to at most `1`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.3 (via Will et al. 2007). -/
theorem sum_pairProb_le_one_of_fst (X : Finset (ℕ × ℕ)) (i : ℕ) (hX : ∀ a ∈ X, a.1 = i) :
    ∑ a ∈ X, E.pairProb a ≤ 1 :=
  E.sum_prob_le_one X _ fun P hP a ha b hb hap hbp => by
    by_contra hne
    exact ((E.isStructure P hP).disjoint a hap b hbp hne).1 (by rw [hX a ha, hX b hb])

/-- **Pairs with a common right end.** The probabilities of pairs that all end at position `i` sum
to at most `1`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.3 (via Will et al. 2007). -/
theorem sum_pairProb_le_one_of_snd (X : Finset (ℕ × ℕ)) (i : ℕ) (hX : ∀ a ∈ X, a.2 = i) :
    ∑ a ∈ X, E.pairProb a ≤ 1 :=
  E.sum_prob_le_one X _ fun P hP a ha b hb hap hbp => by
    by_contra hne
    exact ((E.isStructure P hP).disjoint a hap b hbp hne).2.2.2 (by rw [hX a ha, hX b hb])

/-- **Disjoint loop events of a position.** For any position `i`, any set `C` of closing pairs and
any set `I` of left ends, the events "`i` is unpaired in the loop closed by `c`" and "`(i', i)` lies
directly in the loop closed by `c`" (`c ∈ C`, `i' ∈ I`) are pairwise disjoint, so their
probabilities sum to at most `1`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.3, proof of Theorem 1. -/
theorem sum_loopProb_le_one (C : Finset (Option (ℕ × ℕ))) (I : Finset ℕ) (i : ℕ) :
    ∑ c ∈ C, (E.unpairedProb c i + ∑ i' ∈ I, E.innerProb c (i', i)) ≤ 1 := by
  have h := E.sum_prob_add_sum_prob_le_one C (C ×ˢ I)
    (fun c P => Unpaired P i ∧ InLoop P c i) (fun y P => (y.2, i) ∈ P ∧ InLoop P y.1 y.2)
    (fun P hP c _ c' _ h h' => h.2.unique (E.isStructure P hP) h'.2)
    (fun P hP y _ y' _ h h' => by
      have hS := E.isStructure P hP
      have h12 : y.2 = y'.2 := by
        by_contra hne
        exact (hS.disjoint _ h.1 _ h'.1 (by simp [hne])).2.2.2 rfl
      have h1 : y.1 = y'.1 := h.2.unique hS (h12 ▸ h'.2)
      exact Prod.ext h1 h12)
    (fun P _ c _ y _ h h' => (h.1 _ h'.1).2 rfl)
  rw [sum_add_distrib, sum_product] at *
  exact h


/-! ### Candidate pairs and represented positions -/

/-- **Candidate base pairs.** The candidate set `P` of condition (C1): the pairs `a = (i, j)` of
positions of `s` with `i < j` and `Pr[a | A] ≥ θ₁`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3 and Section 3.3.1, Definition 2 (C1). -/
def candidates (θ₁ : 𝕜) : Finset (ℕ × ℕ) :=
  (range s.length ×ˢ range s.length).filter fun a => a.1 < a.2 ∧ θ₁ ≤ E.pairProb a

omit [IsStrictOrderedRing 𝕜] in
/-- **Membership in the candidate set.** A pair `a` is a candidate for `θ₁` if and only if its
ends are positions of `s` with `a.1 < a.2` and `θ₁ ≤ Pr[a | A]`:
`a ∈ E.candidates θ₁ ↔ a.1 < s.length ∧ a.2 < s.length ∧ a.1 < a.2 ∧ θ₁ ≤ E.pairProb a`. -/
theorem mem_candidates {θ₁ : 𝕜} {a : ℕ × ℕ} :
    a ∈ E.candidates θ₁ ↔ a.1 < s.length ∧ a.2 < s.length ∧ a.1 < a.2 ∧ θ₁ ≤ E.pairProb a := by
  simp [candidates, and_assoc]

/-- **Candidate pairs ending at a position.** The candidate pairs `a` with right end `a.2 = i`; the
base-pair-match case of the recursion at a position `i` ranges over them.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.3. -/
def endsAt (θ₁ : 𝕜) (i : ℕ) : Finset (ℕ × ℕ) :=
  (E.candidates θ₁).filter fun a => a.2 = i

/-- **Represented position.** Position `i` is represented for the pair `a` (Definition 3) if
`a.1 < i < a.2` and either `Pr[i ∈ loop(a) | A] ≥ θ₂`, or some candidate pair `(i', i)` with
`a.1 < i'` has `Pr[(i', i) ∈ loop(a) | A] ≥ θ₃`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.2, Definition 3. -/
def IsRepresented (θ₁ θ₂ θ₃ : 𝕜) (a : ℕ × ℕ) (i : ℕ) : Prop :=
  a.1 < i ∧ i < a.2 ∧ (θ₂ ≤ E.unpairedProb (some a) i ∨
    ∃ i' ∈ Ioo a.1 i, (i', i) ∈ E.candidates θ₁ ∧ θ₃ ≤ E.innerProb (some a) (i', i))

/-- `IsRepresented` is decidable. -/
instance (θ₁ θ₂ θ₃ : 𝕜) (a : ℕ × ℕ) : DecidablePred (E.IsRepresented θ₁ θ₂ θ₃ a) := fun _ => by
  unfold IsRepresented; infer_instance

/-- **Represented positions of a pair.** The positions of `s` represented for the pair `a`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.2, Definition 3. -/
def representedSet (θ₁ θ₂ θ₃ : 𝕜) (a : ℕ × ℕ) : Finset ℕ :=
  (range s.length).filter (E.IsRepresented θ₁ θ₂ θ₃ a)

/-- **Candidates per left end.** For every position `i`, the number of candidate pairs starting at
`i`, times `θ₁`, is at most `1`; for `θ₁ > 0`, at most `1 / θ₁` candidate pairs start at `i`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.3 ("constantly bounded by 1/θ₁"). -/
theorem card_filter_fst_mul_le_one (θ₁ : 𝕜) (i : ℕ) :
    (((E.candidates θ₁).filter fun a => a.1 = i).card : 𝕜) * θ₁ ≤ 1 := by
  rw [← nsmul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ fun a ha =>
    (E.mem_candidates.mp (mem_filter.mp ha).1).2.2.2).trans
    (E.sum_pairProb_le_one_of_fst _ i fun a ha => (mem_filter.mp ha).2)

/-- **Candidates per right end.** For every position `i`, the number of candidate pairs ending at
`i`, times `θ₁`, is at most `1`: `((E.endsAt θ₁ i).card : 𝕜) * θ₁ ≤ 1`. Background: for `θ₁ > 0`
this leaves at most `1 / θ₁` candidate pairs ending at `i` in each sequence; see `caseCount_mul_le`
for the bound on the total number of recursion cases.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.3. -/
theorem card_endsAt_mul_le_one (θ₁ : 𝕜) (i : ℕ) : ((E.endsAt θ₁ i).card : 𝕜) * θ₁ ≤ 1 := by
  rw [← nsmul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ fun a ha =>
    (E.mem_candidates.mp (mem_filter.mp ha).1).2.2.2).trans
    (E.sum_pairProb_le_one_of_snd _ i fun a ha => (mem_filter.mp ha).2)

/-- **Each position is represented for few pairs.** For every position `i`, the number `#sp_A(i)` of
candidate pairs `a` for which `i` is represented, times `min θ₂ θ₃`, is at most `1`: the represented
events have probability at least `min θ₂ θ₃` each and are disjoint over `a`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.3, proof of Theorem 1. -/
theorem card_represented_mul_le_one (θ₁ θ₂ θ₃ : 𝕜) (i : ℕ) :
    (((E.candidates θ₁).filter fun a => E.IsRepresented θ₁ θ₂ θ₃ a i).card : 𝕜) *
      min θ₂ θ₃ ≤ 1 := by
  set F := (E.candidates θ₁).filter fun a => E.IsRepresented θ₁ θ₂ θ₃ a i
  have hterm : ∀ a ∈ F, min θ₂ θ₃ ≤
      E.unpairedProb (some a) i + ∑ i' ∈ range s.length, E.innerProb (some a) (i', i) := by
    intro a ha
    obtain ⟨-, -, h | ⟨i', -, hc, h3⟩⟩ := (mem_filter.mp ha).2
    · exact (min_le_left _ _).trans (h.trans
        (le_add_of_nonneg_right (sum_nonneg fun _ _ => E.innerProb_nonneg _ _)))
    · have hi'n : i' ∈ range s.length := mem_range.mpr (E.mem_candidates.mp hc).1
      exact (min_le_right _ _).trans (h3.trans ((single_le_sum
        (f := fun i' => E.innerProb (some a) (i', i)) (fun _ _ => E.innerProb_nonneg _ _)
        hi'n).trans (le_add_of_nonneg_left (E.unpairedProb_nonneg _ _))))
  rw [← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ _ _ hterm).trans ?_
  rw [← sum_image (f := fun c => E.unpairedProb c i + ∑ i' ∈ range s.length, E.innerProb c (i', i))
    (s := F) (g := some) (fun _ _ _ _ h => Option.some_injective _ h)]
  exact E.sum_loopProb_le_one _ _ i

/-- **Total number of represented positions.** Summed over the candidate pairs, the numbers of
represented positions, times `min θ₂ θ₃`, are at most the length of `s` (double counting with
`card_represented_mul_le_one`).

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.3, proof of Theorem 1. -/
theorem sum_card_representedSet_mul_le (θ₁ θ₂ θ₃ : 𝕜) :
    (∑ a ∈ E.candidates θ₁, ((E.representedSet θ₁ θ₂ θ₃ a).card : 𝕜)) * min θ₂ θ₃ ≤
      s.length := by
  have hswap : ∑ a ∈ E.candidates θ₁, ((E.representedSet θ₁ θ₂ θ₃ a).card : 𝕜) =
      ∑ i ∈ range s.length,
        (((E.candidates θ₁).filter fun a => E.IsRepresented θ₁ θ₂ θ₃ a i).card : 𝕜) := by
    simp only [representedSet, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    exact sum_comm
  rw [hswap, sum_mul]
  calc _ ≤ ∑ _i ∈ range s.length, (1 : 𝕜) :=
        sum_le_sum fun i _ => E.card_represented_mul_le_one θ₁ θ₂ θ₃ i
    _ = s.length := by simp

/-- **Linearly many candidates.** The number of candidate pairs, times `θ₁`, is at most the length
of `s`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3 ("only linearly many base pairs") and Section 3.3.3. -/
theorem card_candidates_mul_le (θ₁ : 𝕜) : ((E.candidates θ₁).card : 𝕜) * θ₁ ≤ s.length := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range s.length)
    (fun a ha => mem_range.mpr (E.mem_candidates.mp ha).1)]
  push_cast
  rw [sum_mul]
  calc _ ≤ ∑ _i ∈ range s.length, (1 : 𝕜) :=
        sum_le_sum fun i _ => E.card_filter_fst_mul_le_one θ₁ i
    _ = s.length := by simp

end Ensemble

/-! ### Two ensembles: product weights and the Boltzmann distribution -/

section Ensembles

variable {B : Type*}

/-- **Product-weight ensemble.** The ensemble of all secondary structures of `s` weighted by the
product `PartitionFunction.weight w` of nonnegative base-pair weights, the additive energy model of
the McCaskill module.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3 ("the base pair probabilities are the immediate
outcome of McCaskill's original algorithm"). -/
noncomputable def ofWeight (pair : B → B → Prop) (m : ℕ) (s : List B) (w : ℕ → ℕ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) : Ensemble pair m s ℝ where
  support := PartitionFunction.structures pair m s
  weight := PartitionFunction.weight w
  isStructure P hP := (PartitionFunction.mem_structures pair m s P).mp hP
  weight_nonneg _ _ := prod_nonneg fun p _ => hw p.1 p.2

/-- **McCaskill base-pair probabilities.** For the product-weight ensemble, `pairProb` is the
base-pair probability `PartitionFunction.pairProb` of the McCaskill module.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3. -/
theorem pairProb_ofWeight (pair : B → B → Prop) (m : ℕ) (s : List B) (w : ℕ → ℕ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (a : ℕ × ℕ) :
    (ofWeight pair m s w hw).pairProb a = PartitionFunction.pairProb pair m s w a.1 a.2 := rfl

/-- **Boltzmann ensemble of a loop energy model.** All secondary structures of `s`, the structure
`P` weighted by `exp (-freeEnergy L P / RT)` for the loop energy model `L` (`Zuker.freeEnergy`) at
thermal energy `RT`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3 ("Boltzmann-distributed ... in a loop-based energy
model"). -/
noncomputable def boltzmann (pair : B → B → Prop) (m : ℕ) (s : List B) (L : LoopEnergy)
    (RT : ℝ) : Ensemble pair m s ℝ where
  support := PartitionFunction.structures pair m s
  weight P := Real.exp (-freeEnergy L P / RT)
  isStructure P hP := (PartitionFunction.mem_structures pair m s P).mp hP
  weight_nonneg _ _ := (Real.exp_pos _).le

/-- **The Boltzmann ensemble is normalized.** The total probability of the Boltzmann ensemble is
`1`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3. -/
theorem prob_true_boltzmann (pair : B → B → Prop) (m : ℕ) (s : List B) (L : LoopEnergy)
    (RT : ℝ) : (boltzmann pair m s L RT).prob (fun _ => True) = 1 := by
  have he : (∅ : Finset (ℕ × ℕ)) ∈ PartitionFunction.structures pair m s :=
    (PartitionFunction.mem_structures pair m s ∅).mpr ⟨by simp, by simp, by simp, by simp⟩
  have hpos : 0 < ∑ P ∈ PartitionFunction.structures pair m s,
      Real.exp (-freeEnergy L P / RT) :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨_, he⟩
  simp only [Ensemble.prob, boltzmann]
  rw [filter_true_of_mem fun _ _ => trivial]
  exact div_self hpos.ne'

end Ensembles


/-! ### Structure alignment triples and sparse triples -/

section Triples

/-- **Alignment.** A set `Al` of edges `(i, k)` between positions `i < n` of `A` and `k < m` of `B`
that do not cross: `i < i'` implies `k < k'`, and `i = i'` exactly when `k = k'`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 2 ("Alignments"). -/
def IsAlignment (n m : ℕ) (Al : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ Al, e.1 < n ∧ e.2 < m) ∧
    ∀ e ∈ Al, ∀ f ∈ Al, (e.1 < f.1 → e.2 < f.2) ∧ (e.1 = f.1 ↔ e.2 = f.2)

/-- `IsAlignment` is decidable. -/
instance (n m : ℕ) (Al : Finset (ℕ × ℕ)) : Decidable (IsAlignment n m Al) := by
  unfold IsAlignment; infer_instance

variable {B B' : Type*}

/-- **Structure alignment triple.** `(S, T, Al)` is a structure alignment triple of `sA` and `sB`
(Definition 1, Sankoff's dependencies): `S` and `T` are secondary structures, `Al` is an alignment,
and every pair of `S` is covered (matched end to end with a pair of `T`) or is the branch of a
`2`-loop closed by a pair `p ∈ S` whose positions are all deleted, and symmetrically for `T`.
External pairs (whose parent is the pseudo pair) must be covered, as Section 2.1 requires.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 2 ("Alignments"), Section 2.1 and Section 2.1.2,
Definition 1. -/
structure IsTriple (pairA : B → B → Prop) (hA : ℕ) (sA : List B) (pairB : B' → B' → Prop)
    (hB : ℕ) (sB : List B') (S T Al : Finset (ℕ × ℕ)) : Prop where
  /-- `S` is a secondary structure of `sA`. -/
  structureA : IsStructure pairA hA sA S
  /-- `T` is a secondary structure of `sB`. -/
  structureB : IsStructure pairB hB sB T
  /-- `Al` is an alignment of `sA` and `sB`. -/
  alignment : IsAlignment sA.length sB.length Al
  /-- Each pair of `S` is covered or lies in a deleted `2`-loop of `S`. -/
  coverA : ∀ a ∈ S, (∃ b ∈ T, (a.1, b.1) ∈ Al ∧ (a.2, b.2) ∈ Al) ∨
    ∃ p ∈ S, InLoop S (some p) a.1 ∧ (branches S p).card = 1 ∧
      ∀ k ∈ Ioo p.1 p.2, InLoop S (some p) k → ∀ e ∈ Al, e.1 ≠ k
  /-- Each pair of `T` is covered or lies in an inserted `2`-loop of `T`. -/
  coverB : ∀ b ∈ T, (∃ a ∈ S, (a.1, b.1) ∈ Al ∧ (a.2, b.2) ∈ Al) ∨
    ∃ q ∈ T, InLoop T (some q) b.1 ∧ (branches T q).card = 1 ∧
      ∀ k ∈ Ioo q.1 q.2, InLoop T (some q) k → ∀ e ∈ Al, e.2 ≠ k

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
variable {pairA : B → B → Prop} {hA : ℕ} {sA : List B} {pairB : B' → B' → Prop} {hB : ℕ}
  {sB : List B'}

/-- **Sparse triple.** A structure alignment triple is sparse (Definition 2) if (C1) its pairs have
probability at least `θ₁`, (C2) each edge joining two unpaired internal bases has unpaired-in-loop
probabilities at least `θ₂` in the loops of their parents, and (C3) each internal pair has
pair-in-loop probability at least `θ₃` in the loop of its parent.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.1, Definition 2. -/
structure IsSparse (EA : Ensemble pairA hA sA 𝕜) (EB : Ensemble pairB hB sB 𝕜)
    (θ₁ θ₂ θ₃ : 𝕜) (S T Al : Finset (ℕ × ℕ)) : Prop where
  /-- A structure alignment triple. -/
  triple : IsTriple pairA hA sA pairB hB sB S T Al
  /-- (C1) for `A`. -/
  pairA : ∀ a ∈ S, θ₁ ≤ EA.pairProb a
  /-- (C1) for `B`. -/
  pairB : ∀ b ∈ T, θ₁ ≤ EB.pairProb b
  /-- (C2). -/
  matchLoop : ∀ e ∈ Al, Unpaired S e.1 → Unpaired T e.2 → ∀ p ∈ S, ∀ q ∈ T,
    InLoop S (some p) e.1 → InLoop T (some q) e.2 →
      θ₂ ≤ EA.unpairedProb (some p) e.1 ∧ θ₂ ≤ EB.unpairedProb (some q) e.2
  /-- (C3) for `A`. -/
  innerA : ∀ a ∈ S, ∀ p ∈ S, InLoop S (some p) a.1 → θ₃ ≤ EA.innerProb (some p) a
  /-- (C3) for `B`. -/
  innerB : ∀ b ∈ T, ∀ q ∈ T, InLoop T (some q) b.1 → θ₃ ≤ EB.innerProb (some q) b

namespace IsSparse

variable {EA : Ensemble pairA hA sA 𝕜} {EB : Ensemble pairB hB sB 𝕜} {θ₁ θ₂ θ₃ : 𝕜}
  {S T Al : Finset (ℕ × ℕ)}

private theorem mem_candidates_of_structure {C : Type*} {pair : C → C → Prop} {h : ℕ}
    {s : List C} {P : Finset (ℕ × ℕ)} (E : Ensemble pair h s 𝕜) (hP : IsStructure pair h s P)
    (hθ : ∀ a ∈ P, θ₁ ≤ E.pairProb a) {a : ℕ × ℕ} (ha : a ∈ P) : a ∈ E.candidates θ₁ := by
  obtain ⟨x, y, hx, hy, -⟩ := hP.compl a ha
  have h₁ := (List.getElem?_eq_some_iff.mp hx).choose
  have h₂ := (List.getElem?_eq_some_iff.mp hy).choose
  have hl := hP.loop a ha
  exact E.mem_candidates.mpr ⟨h₁, h₂, by omega, hθ a ha⟩

/-- **Sparse triples use candidate pairs.**

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.1, paragraph after Definition 2 ("only matrices for
base pairs a and b satisfying Condition (C1) are considered"). -/
theorem subset_candidates (h : IsSparse EA EB θ₁ θ₂ θ₃ S T Al) :
    S ⊆ EA.candidates θ₁ ∧ T ⊆ EB.candidates θ₁ :=
  ⟨fun _ ha => mem_candidates_of_structure EA h.triple.structureA h.pairA ha,
    fun _ hb => mem_candidates_of_structure EB h.triple.structureB h.pairB hb⟩

/-- **Matched bases are represented.** In a sparse triple, the ends of an edge joining two unpaired
internal bases are represented for the pairs closing their loops, so the base-match case is needed
only at represented entries.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.2. -/
theorem isRepresented_of_mem (h : IsSparse EA EB θ₁ θ₂ θ₃ S T Al) {e : ℕ × ℕ} (he : e ∈ Al)
    (hu : Unpaired S e.1) (hv : Unpaired T e.2) {p q : ℕ × ℕ} (hp : InLoop S (some p) e.1)
    (hq : InLoop T (some q) e.2) :
    EA.IsRepresented θ₁ θ₂ θ₃ p e.1 ∧ EB.IsRepresented θ₁ θ₂ θ₃ q e.2 := by
  obtain ⟨h₂, h₂'⟩ := h.matchLoop e he hu hv p hp.1 q hq.1 hp hq
  exact ⟨⟨hp.2.1, hp.2.2.1, Or.inl h₂⟩, ⟨hq.2.1, hq.2.2.1, Or.inl h₂'⟩⟩

private theorem snd_lt_of_inLoop {C : Type*} {pair : C → C → Prop} {h : ℕ} {s : List C}
    {P : Finset (ℕ × ℕ)} (hP : IsStructure pair h s P) {a p : ℕ × ℕ} (ha : a ∈ P)
    (hp : InLoop P (some p) a.1) : a.1 < a.2 ∧ a.2 < p.2 := by
  obtain ⟨hpP, h1, h2, -⟩ := hp
  have hl := hP.loop a ha
  have hne : a ≠ p := by rintro rfl; omega
  have hd := hP.disjoint a ha p hpP hne
  have hc := hP.noncrossing p hpP a ha
  omega

/-- **Inner pairs of `A` end at represented positions.** In a sparse triple, every internal pair `a`
of `S` ends at a position represented for the pair closing its loop.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Appendix, proof of Lemma 1 ("Consequently, j' is represented").
-/
theorem isRepresented_snd_left (h : IsSparse EA EB θ₁ θ₂ θ₃ S T Al) {a p : ℕ × ℕ} (ha : a ∈ S)
    (hp : InLoop S (some p) a.1) : EA.IsRepresented θ₁ θ₂ θ₃ p a.2 := by
  obtain ⟨h12, h2p⟩ := snd_lt_of_inLoop h.triple.structureA ha hp
  refine ⟨by have := hp.2.1; omega, h2p, Or.inr ⟨a.1, mem_Ioo.mpr ⟨hp.2.1, h12⟩, ?_, ?_⟩⟩
  · exact h.subset_candidates.1 ha
  · exact h.innerA a ha p hp.1 hp

/-- **Inner pairs of `B` end at represented positions.** In a sparse triple, every internal pair `b`
of `T` ends at a position represented for the pair closing its loop.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Appendix, proof of Lemma 1. -/
theorem isRepresented_snd_right (h : IsSparse EA EB θ₁ θ₂ θ₃ S T Al) {b q : ℕ × ℕ}
    (hb : b ∈ T) (hq : InLoop T (some q) b.1) : EB.IsRepresented θ₁ θ₂ θ₃ q b.2 := by
  obtain ⟨h12, h2q⟩ := snd_lt_of_inLoop h.triple.structureB hb hq
  refine ⟨by have := hq.2.1; omega, h2q, Or.inr ⟨b.1, mem_Ioo.mpr ⟨hq.2.1, h12⟩, ?_, ?_⟩⟩
  · exact h.subset_candidates.2 hb
  · exact h.innerB b hb q hq.1 hq

end IsSparse

end Triples

/-! ### The loop matrix and Lemma 1 -/

section LoopTable

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- **Loop matrix.** The dynamic programming matrix `M^{ab}` for the interiors of a pair of loops
closed by `a` and `b`, indexed by offsets `x = i - a.1` and `y = k - b.1`. Row and column `0` are
the all-gap boundary, `M(0, y) = y γ` and `M(x, 0) = x γ`. An inner entry is the maximum of the
deletion case `M(x - 1, y) + γ`, the insertion case `M(x, y - 1) + γ`, the base-match case
`M(x - 1, y - 1) + d` if `diag x y = some d`, and the base-pair-match cases `M(u, v) + d` for
`u < x`, `v < y` with `pg u v x y = some d`. In SPARSE, `u + 1` and `v + 1` are the offsets of the
left ends of the matched pairs whose right ends are at offsets `x` and `y`, and `d` scores the
matched pairs with their interiors.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.2 (the M-recursion of PARSE) and Section 3.3.1. -/
def loopTable (γ : R) (diag : ℕ → ℕ → Option R) (pg : ℕ → ℕ → ℕ → ℕ → Option R) :
    ℕ → ℕ → R
  | 0, y => y • γ
  | x + 1, 0 => (x + 1) • γ
  | x + 1, y + 1 =>
      (List.range (x + 1)).foldl (fun acc u => (List.range (y + 1)).foldl (fun acc v =>
          if _h : u ≤ x ∧ v ≤ y then
            match pg u v (x + 1) (y + 1) with
            | some d => max acc (loopTable γ diag pg u v + d)
            | none => acc
          else acc) acc)
        (match diag (x + 1) (y + 1) with
          | some d => max (max (loopTable γ diag pg x (y + 1) + γ)
              (loopTable γ diag pg (x + 1) y + γ)) (loopTable γ diag pg x y + d)
          | none => max (loopTable γ diag pg x (y + 1) + γ) (loopTable γ diag pg (x + 1) y + γ))
termination_by x y => x + y
decreasing_by all_goals omega

end LoopTable


section LoopTable

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
variable (γ : R) (diag : ℕ → ℕ → Option R) (pg : ℕ → ℕ → ℕ → ℕ → Option R)

private theorem le_foldl {α β : Type*} [Preorder α] (g : α → β → α) (hg : ∀ a b, a ≤ g a b)
    (l : List β) (a : α) : a ≤ l.foldl g a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => exact (hg a b).trans (ih (g a b))

private theorem foldl_eq_self {α β : Type*} (g : α → β → α) (hg : ∀ a b, g a b = a)
    (l : List β) (a : α) : l.foldl g a = a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [List.foldl_cons, hg, ih]

omit [IsOrderedAddMonoid R] in
/-- **Boundary row of the loop matrix.** Row `0` of the loop matrix is the all-gap boundary:
`M(0, y) = y • γ`, that is, `loopTable γ diag pg 0 y = y • γ`. -/
theorem loopTable_zero_left (y : ℕ) : loopTable γ diag pg 0 y = y • γ := by
  rw [loopTable]

omit [IsOrderedAddMonoid R] in
/-- **Boundary column of the loop matrix.** Column `0` of the loop matrix is the all-gap boundary:
`M(x, 0) = x • γ`, that is, `loopTable γ diag pg x 0 = x • γ`. -/
theorem loopTable_zero_right (x : ℕ) : loopTable γ diag pg x 0 = x • γ := by
  cases x <;> rw [loopTable]

omit [IsOrderedAddMonoid R] in
private theorem le_init (x y : ℕ) :
    max (loopTable γ diag pg x (y + 1) + γ) (loopTable γ diag pg (x + 1) y + γ) ≤
      loopTable γ diag pg (x + 1) (y + 1) := by
  conv_rhs => rw [loopTable.eq_3]
  refine le_trans ?_ (le_foldl _ (fun acc u => le_foldl _ (fun acc v => by
    split
    · split
      · exact le_max_left _ _
      · exact le_rfl
    · exact le_rfl) _ acc) _ _)
  split
  · exact le_max_left _ _
  · exact le_rfl

omit [IsOrderedAddMonoid R] in
/-- **Insertion bound.** Every entry of the loop matrix is at least its left neighbor plus `γ`. -/
theorem loopTable_add_le_succ_right (x y : ℕ) :
    loopTable γ diag pg x y + γ ≤ loopTable γ diag pg x (y + 1) := by
  cases x with
  | zero => rw [loopTable_zero_left, loopTable_zero_left, succ_nsmul]
  | succ x => exact (le_max_right _ _).trans (le_init γ diag pg x y)

omit [IsOrderedAddMonoid R] in
/-- **Deletion bound.** Every entry of the loop matrix is at least its upper neighbor plus `γ`. -/
theorem loopTable_add_le_succ_left (x y : ℕ) :
    loopTable γ diag pg x y + γ ≤ loopTable γ diag pg (x + 1) y := by
  cases y with
  | zero => rw [loopTable_zero_right, loopTable_zero_right, succ_nsmul]
  | succ y => exact (le_max_left _ _).trans (le_init γ diag pg x y)

omit [IsOrderedAddMonoid R] in
private theorem loopTable_closed (x y : ℕ) (hd : diag (x + 1) (y + 1) = none)
    (hp : ∀ u v, pg u v (x + 1) (y + 1) = none) :
    loopTable γ diag pg (x + 1) (y + 1) =
      max (loopTable γ diag pg x (y + 1) + γ) (loopTable γ diag pg (x + 1) y + γ) := by
  conv_lhs => rw [loopTable.eq_3]
  rw [hd]
  refine foldl_eq_self _ (fun acc u => foldl_eq_self _ (fun acc v => ?_) _ acc) _ _
  split
  · rw [hp]
  · rfl

/-- **Predecessor of a position.** `predecessor rep x` is the largest `x' ≤ x` with `rep x'`, or `0`
(the loop boundary) if there is none.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.2, Definition 3 ("predecessor of i for a"). -/
def predecessor (rep : ℕ → Prop) [DecidablePred rep] : ℕ → ℕ
  | 0 => 0
  | x + 1 => if rep (x + 1) then x + 1 else predecessor rep x

/-- **The predecessor comes first.** The predecessor of `x` is at most `x`:
`predecessor rep x ≤ x`. -/
theorem predecessor_le (rep : ℕ → Prop) [DecidablePred rep] (x : ℕ) : predecessor rep x ≤ x := by
  induction x with
  | zero => exact le_rfl
  | succ x ih =>
    rw [predecessor]
    split
    · exact le_rfl
    · omega

variable (repA repB : ℕ → Prop)

/-- **Unrepresented rows are reached by deletions.** If the base-match and base-pair-match cases are
enabled only at represented positions, a row at an unrepresented position `x + 1` is the previous
row plus `γ`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.2, Lemma 1. -/
theorem loopTable_succ_left_of_not (hdiag : ∀ x y, (diag (x + 1) (y + 1)).isSome →
      repA (x + 1) ∧ repB (y + 1))
    (hpg : ∀ u v x y, (pg u v (x + 1) (y + 1)).isSome → repA (x + 1) ∧ repB (y + 1))
    {x : ℕ} (hx : ¬ repA (x + 1)) (y : ℕ) :
    loopTable γ diag pg (x + 1) y = loopTable γ diag pg x y + γ := by
  induction y with
  | zero => rw [loopTable_zero_right, loopTable_zero_right, succ_nsmul]
  | succ y ih =>
    rw [loopTable_closed γ diag pg x y
      (Option.not_isSome_iff_eq_none.mp fun h => hx (hdiag x y h).1)
      (fun u v => Option.not_isSome_iff_eq_none.mp fun h => hx (hpg u v x y h).1), ih]
    have := loopTable_add_le_succ_right γ diag pg x y
    exact max_eq_left (add_le_add this le_rfl)

/-- **Unrepresented columns are reached by insertions.** If the base-match and base-pair-match cases
are enabled only at represented positions, a column at an unrepresented position `y + 1` is the
previous column plus `γ`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.2, Lemma 1. -/
theorem loopTable_succ_right_of_not (hdiag : ∀ x y, (diag (x + 1) (y + 1)).isSome →
      repA (x + 1) ∧ repB (y + 1))
    (hpg : ∀ u v x y, (pg u v (x + 1) (y + 1)).isSome → repA (x + 1) ∧ repB (y + 1))
    {y : ℕ} (hy : ¬ repB (y + 1)) (x : ℕ) :
    loopTable γ diag pg x (y + 1) = loopTable γ diag pg x y + γ := by
  induction x with
  | zero => rw [loopTable_zero_left, loopTable_zero_left, succ_nsmul]
  | succ x ih =>
    rw [loopTable_closed γ diag pg x y
      (Option.not_isSome_iff_eq_none.mp fun h => hy (hdiag x y h).2)
      (fun u v => Option.not_isSome_iff_eq_none.mp fun h => hy (hpg u v x y h).2), ih]
    have := loopTable_add_le_succ_left γ diag pg x y
    exact max_eq_right (add_le_add this le_rfl)

/-- **Value of unrepresented entries.** If the base-match and base-pair-match cases are enabled only
at entries whose positions are both represented (`repA`, `repB`), every entry of the loop matrix is
the entry at the predecessors plus the gaps, `M(x, y) = M(x*, y*) + (x - x*) γ + (y - y*) γ`, for
every gap score `γ`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.2, Lemma 1. -/
theorem loopTable_eq_predecessor [DecidablePred repA] [DecidablePred repB]
    (hdiag : ∀ x y, (diag (x + 1) (y + 1)).isSome → repA (x + 1) ∧ repB (y + 1))
    (hpg : ∀ u v x y, (pg u v (x + 1) (y + 1)).isSome → repA (x + 1) ∧ repB (y + 1))
    (x y : ℕ) :
    loopTable γ diag pg x y =
      loopTable γ diag pg (predecessor repA x) (predecessor repB y) +
        (x - predecessor repA x) • γ + (y - predecessor repB y) • γ := by
  have hA : ∀ x y, loopTable γ diag pg x y =
      loopTable γ diag pg (predecessor repA x) y + (x - predecessor repA x) • γ := by
    intro x y
    induction x with
    | zero => simp [predecessor]
    | succ x ih =>
      by_cases hx : repA (x + 1)
      · simp [predecessor, hx]
      · have hle := predecessor_le repA x
        rw [loopTable_succ_left_of_not γ diag pg repA repB hdiag hpg hx, ih]
        simp only [predecessor, hx, ↓reduceIte]
        rw [show x + 1 - predecessor repA x = (x - predecessor repA x) + 1 by omega, succ_nsmul,
          add_assoc]
  have hB : ∀ x y, loopTable γ diag pg x y =
      loopTable γ diag pg x (predecessor repB y) + (y - predecessor repB y) • γ := by
    intro x y
    induction y with
    | zero => simp [predecessor]
    | succ y ih =>
      by_cases hy : repB (y + 1)
      · simp [predecessor, hy]
      · have hle := predecessor_le repB y
        rw [loopTable_succ_right_of_not γ diag pg repA repB hdiag hpg hy, ih]
        simp only [predecessor, hy, ↓reduceIte]
        rw [show y + 1 - predecessor repB y = (y - predecessor repB y) + 1 by omega, succ_nsmul,
          add_assoc]
  rw [hA x y, hB (predecessor repA x) y, add_right_comm]

end LoopTable

section SparseLoopTable

variable {B B' : Type*} {pairA : B → B → Prop} {hA : ℕ} {sA : List B}
  {pairB : B' → B' → Prop} {hB : ℕ} {sB : List B'}
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
variable (EA : Ensemble pairA hA sA 𝕜) (EB : Ensemble pairB hB sB 𝕜) (θ₁ θ₂ θ₃ : 𝕜)
  (σ : ℕ → ℕ → R) (γ : R) (score : ℕ × ℕ → ℕ × ℕ → R) (a b : ℕ × ℕ)

/-- **Sparsified loop matrix.** The loop matrix `M^{ab}` of SPARSE for the loops closed by `a` and
`b`: the base match of positions `i = a.1 + x` and `k = b.1 + y` is enabled when both are unpaired
in their loops with probability at least `θ₂` (C2), and the match of a candidate pair `a₁` ending at
`i` with a candidate pair `b₁` ending at `k` when both lie in the loops with probability at least
`θ₃` (C1, C3); it scores `σ i k` and `score a₁ b₁` (the source's `D(a₁, b₁) + Ψ_{a₁} + Ψ_{b₁}` plus
the scores of the matched ends).

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.2 and Section 3.3.1. -/
def sparseLoopTable : ℕ → ℕ → R :=
  loopTable γ
    (fun x y => if a.1 + x < a.2 ∧ b.1 + y < b.2 ∧ θ₂ ≤ EA.unpairedProb (some a) (a.1 + x) ∧
        θ₂ ≤ EB.unpairedProb (some b) (b.1 + y) then some (σ (a.1 + x) (b.1 + y)) else none)
    (fun u v x y => if a.1 + x < a.2 ∧ b.1 + y < b.2 ∧
        (a.1 + u + 1, a.1 + x) ∈ EA.candidates θ₁ ∧ (b.1 + v + 1, b.1 + y) ∈ EB.candidates θ₁ ∧
        θ₃ ≤ EA.innerProb (some a) (a.1 + u + 1, a.1 + x) ∧
        θ₃ ≤ EB.innerProb (some b) (b.1 + v + 1, b.1 + y) then
      some (score (a.1 + u + 1, a.1 + x) (b.1 + v + 1, b.1 + y)) else none)

/-- **Lemma 1 for SPARSE.** Every entry of the sparsified loop matrix is the entry at the
predecessors, for the represented positions of `a` and `b`, plus the gaps:
`M^{ab}(i, k) = M^{ab}(i*, k*) + (i - i*) γ + (k - k*) γ`, here in offsets.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.2, Lemma 1. -/
theorem sparseLoopTable_eq_predecessor (x y : ℕ) :
    sparseLoopTable EA EB θ₁ θ₂ θ₃ σ γ score a b x y =
      sparseLoopTable EA EB θ₁ θ₂ θ₃ σ γ score a b
          (predecessor (fun x => EA.IsRepresented θ₁ θ₂ θ₃ a (a.1 + x)) x)
          (predecessor (fun y => EB.IsRepresented θ₁ θ₂ θ₃ b (b.1 + y)) y) +
        (x - predecessor (fun x => EA.IsRepresented θ₁ θ₂ θ₃ a (a.1 + x)) x) • γ +
        (y - predecessor (fun y => EB.IsRepresented θ₁ θ₂ θ₃ b (b.1 + y)) y) • γ := by
  refine loopTable_eq_predecessor _ _ _ _ _ (fun x y h => ?_) (fun u v x y h => ?_) x y
  · split at h
    · rename_i hc
      exact ⟨⟨by omega, hc.1, Or.inl hc.2.2.1⟩, ⟨by omega, hc.2.1, Or.inl hc.2.2.2⟩⟩
    · exact absurd h (by simp)
  · split at h
    · rename_i hc
      obtain ⟨h1, h2, ha, hb, h3, h3'⟩ := hc
      have ha' := EA.mem_candidates.mp ha
      have hb' := EB.mem_candidates.mp hb
      exact ⟨⟨by omega, h1, Or.inr ⟨a.1 + u + 1, mem_Ioo.mpr ⟨by omega, ha'.2.2.1⟩, ha, h3⟩⟩,
        ⟨by omega, h2, Or.inr ⟨b.1 + v + 1, mem_Ioo.mpr ⟨by omega, hb'.2.2.1⟩, hb, h3'⟩⟩⟩
    · exact absurd h (by simp)

end SparseLoopTable


/-! ### Quadratic time and space -/

section Complexity

variable {B B' : Type*} {pairA : B → B → Prop} {hA : ℕ} {sA : List B}
  {pairB : B' → B' → Prop} {hB : ℕ} {sB : List B'}
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable (EA : Ensemble pairA hA sA 𝕜) (EB : Ensemble pairB hB sB 𝕜) (θ₁ θ₂ θ₃ : 𝕜)

/-- **Stored entries.** The number of matrix entries SPARSE stores: the represented entries of
`M^{ab}` for candidate pairs `a` of `A` and `b` of `B`, all `n m` entries of the matrix of the
external loops, one entry `D(a, b)` per pair of candidates, and the represented entries of
`I_A^{ab}` and `I_B^{ab}`.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.3, proof of Theorem 1. -/
def entryCount : ℕ :=
  (∑ a ∈ EA.candidates θ₁, ∑ b ∈ EB.candidates θ₁,
      (EA.representedSet θ₁ θ₂ θ₃ a).card * (EB.representedSet θ₁ θ₂ θ₃ b).card) +
    sA.length * sB.length + (EA.candidates θ₁).card * (EB.candidates θ₁).card +
    ∑ a ∈ EA.candidates θ₁, ∑ b ∈ EB.candidates θ₁,
      ((EA.representedSet θ₁ θ₂ θ₃ a).card + (EB.representedSet θ₁ θ₂ θ₃ b).card)

/-- **Evaluated recursion cases.** The number of recursion cases SPARSE evaluates, one unit per
case: at each stored entry of an `M` matrix three cases plus one per pair of candidate pairs ending
at its positions, three cases per entry `D(a, b)`, and at each represented entry of `I_A^{ab}` or
`I_B^{ab}` one case plus one per candidate pair ending at its position.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.2 and Section 3.3.3, proof of Theorem 1. -/
def caseCount : ℕ :=
  (∑ a ∈ EA.candidates θ₁, ∑ b ∈ EB.candidates θ₁, ∑ i ∈ EA.representedSet θ₁ θ₂ θ₃ a,
      ∑ k ∈ EB.representedSet θ₁ θ₂ θ₃ b, (3 + (EA.endsAt θ₁ i).card * (EB.endsAt θ₁ k).card)) +
    (∑ i ∈ range sA.length, ∑ k ∈ range sB.length,
      (3 + (EA.endsAt θ₁ i).card * (EB.endsAt θ₁ k).card)) +
    3 * ((EA.candidates θ₁).card * (EB.candidates θ₁).card) +
    ∑ a ∈ EA.candidates θ₁, ∑ b ∈ EB.candidates θ₁,
      ((∑ i ∈ EA.representedSet θ₁ θ₂ θ₃ a, (1 + (EA.endsAt θ₁ i).card)) +
        ∑ k ∈ EB.representedSet θ₁ θ₂ θ₃ b, (1 + (EB.endsAt θ₁ k).card))

private theorem sum_sum_mul_le {ι κ : Type*} (I : Finset ι) (K : Finset κ) (g : ι → κ → 𝕜)
    (t c : 𝕜) (h : ∀ i ∈ I, ∀ k ∈ K, g i k * t ≤ c) :
    (∑ i ∈ I, ∑ k ∈ K, g i k) * t ≤ c * (I.card * K.card) := by
  rw [sum_mul]
  calc ∑ i ∈ I, (∑ k ∈ K, g i k) * t ≤ ∑ _i ∈ I, c * K.card := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_mul]
        calc ∑ k ∈ K, g i k * t ≤ ∑ _k ∈ K, c := sum_le_sum fun k hk => h i hi k hk
          _ = c * K.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ = c * (I.card * K.card) := by rw [sum_const, nsmul_eq_mul]; ring

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem sum_sum_add (PA PB : Finset (ℕ × ℕ)) (f g : ℕ × ℕ → 𝕜) :
    ∑ a ∈ PA, ∑ b ∈ PB, (f a + g b) =
      (PB.card : 𝕜) * ∑ a ∈ PA, f a + (PA.card : 𝕜) * ∑ b ∈ PB, g b := by
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]

/-- **Quadratic space.** For thresholds in `[0, 1]`, the number of entries SPARSE stores, times
`θ₁² min(θ₂, θ₃)²`, is at most `5 n m`; so for thresholds in `(0, 1]` it stores at most
`5 n m / (θ₁² min(θ₂, θ₃)²)` entries.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.3, Theorem 1. -/
theorem entryCount_mul_le (h₁ : θ₁ ∈ Set.Icc (0 : 𝕜) 1) (h₂ : θ₂ ∈ Set.Icc (0 : 𝕜) 1)
    (h₃ : θ₃ ∈ Set.Icc (0 : 𝕜) 1) :
    (entryCount EA EB θ₁ θ₂ θ₃ : 𝕜) * (θ₁ ^ 2 * min θ₂ θ₃ ^ 2) ≤
      5 * ((sA.length : 𝕜) * sB.length) := by
  have hμ0 : 0 ≤ min θ₂ θ₃ := le_min h₂.1 h₃.1
  have hμ1 : min θ₂ θ₃ ≤ 1 := (min_le_left _ _).trans h₂.2
  have hSA := EA.sum_card_representedSet_mul_le θ₁ θ₂ θ₃
  have hSB := EB.sum_card_representedSet_mul_le θ₁ θ₂ θ₃
  have hPA := EA.card_candidates_mul_le θ₁
  have hPB := EB.card_candidates_mul_le θ₁
  set μ := min θ₂ θ₃
  set SA : 𝕜 := ∑ a ∈ EA.candidates θ₁, ((EA.representedSet θ₁ θ₂ θ₃ a).card : 𝕜)
  set SB : 𝕜 := ∑ b ∈ EB.candidates θ₁, ((EB.representedSet θ₁ θ₂ θ₃ b).card : 𝕜)
  set PA : 𝕜 := ((EA.candidates θ₁).card : 𝕜)
  set PB : 𝕜 := ((EB.candidates θ₁).card : 𝕜)
  set n : 𝕜 := (sA.length : 𝕜)
  set m : 𝕜 := (sB.length : 𝕜)
  have hcast : (entryCount EA EB θ₁ θ₂ θ₃ : 𝕜) =
      SA * SB + n * m + PA * PB + (PB * SA + PA * SB) := by
    simp only [entryCount]
    push_cast
    rw [sum_sum_add, sum_mul_sum]
  have hSA0 : 0 ≤ SA := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hSB0 : 0 ≤ SB := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hPA0 : 0 ≤ PA := Nat.cast_nonneg _
  have hPB0 : 0 ≤ PB := Nat.cast_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have ht1 : θ₁ ^ 2 * μ ^ 2 ≤ 1 := by
    have := pow_le_one₀ h₁.1 h₁.2 (n := 2)
    have := pow_le_one₀ hμ0 hμ1 (n := 2)
    nlinarith [sq_nonneg θ₁, sq_nonneg μ]
  have ht0 : 0 ≤ θ₁ ^ 2 * μ ^ 2 := by positivity
  have e1 : SA * SB * (θ₁ ^ 2 * μ ^ 2) ≤ n * m := by
    have h := mul_le_mul hSA hSB (mul_nonneg hSB0 hμ0) hn0
    have h' : SA * μ * (SB * μ) * θ₁ ^ 2 ≤ SA * μ * (SB * μ) :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ h₁.1 h₁.2)
    nlinarith
  have e2 : n * m * (θ₁ ^ 2 * μ ^ 2) ≤ n * m := mul_le_of_le_one_right (by positivity) ht1
  have e3 : PA * PB * (θ₁ ^ 2 * μ ^ 2) ≤ n * m := by
    have h := mul_le_mul hPA hPB (mul_nonneg hPB0 h₁.1) hn0
    have h' : PA * θ₁ * (PB * θ₁) * μ ^ 2 ≤ PA * θ₁ * (PB * θ₁) :=
      mul_le_of_le_one_right (by have := h₁.1; positivity) (pow_le_one₀ hμ0 hμ1)
    nlinarith
  have e4 : PB * SA * (θ₁ ^ 2 * μ ^ 2) ≤ n * m := by
    have h := mul_le_mul hPB hSA (mul_nonneg hSA0 hμ0) hm0
    have h' : PB * θ₁ * (SA * μ) * (θ₁ * μ) ≤ PB * θ₁ * (SA * μ) :=
      mul_le_of_le_one_right (by have := h₁.1; positivity)
        (by nlinarith [mul_le_mul h₁.2 hμ1 hμ0 zero_le_one])
    nlinarith
  have e5 : PA * SB * (θ₁ ^ 2 * μ ^ 2) ≤ n * m := by
    have h := mul_le_mul hPA hSB (mul_nonneg hSB0 hμ0) hn0
    have h' : PA * θ₁ * (SB * μ) * (θ₁ * μ) ≤ PA * θ₁ * (SB * μ) :=
      mul_le_of_le_one_right (by have := h₁.1; positivity)
        (by nlinarith [mul_le_mul h₁.2 hμ1 hμ0 zero_le_one])
    nlinarith
  rw [hcast]
  nlinarith

private theorem sum_mul_le_sum {ι : Type*} (J : Finset ι) (g h : ι → 𝕜) (t : 𝕜)
    (hgh : ∀ j ∈ J, g j * t ≤ h j) : (∑ j ∈ J, g j) * t ≤ ∑ j ∈ J, h j := by
  rw [sum_mul]
  exact sum_le_sum hgh

/-- **Quadratic time.** For thresholds in `[0, 1]`, the number of recursion cases SPARSE evaluates,
times `θ₁² min(θ₂, θ₃)²`, is at most `15 n m`; so for thresholds in `(0, 1]` it evaluates at most
`15 n m / (θ₁² min(θ₂, θ₃)²)` recursion cases.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 3.3.3, Theorem 1. -/
theorem caseCount_mul_le (h₁ : θ₁ ∈ Set.Icc (0 : 𝕜) 1) (h₂ : θ₂ ∈ Set.Icc (0 : 𝕜) 1)
    (h₃ : θ₃ ∈ Set.Icc (0 : 𝕜) 1) :
    (caseCount EA EB θ₁ θ₂ θ₃ : 𝕜) * (θ₁ ^ 2 * min θ₂ θ₃ ^ 2) ≤
      15 * ((sA.length : 𝕜) * sB.length) := by
  have hμ0 : 0 ≤ min θ₂ θ₃ := le_min h₂.1 h₃.1
  have hμ1 : min θ₂ θ₃ ≤ 1 := (min_le_left _ _).trans h₂.2
  have hθ0 := h₁.1
  have hSA := EA.sum_card_representedSet_mul_le θ₁ θ₂ θ₃
  have hSB := EB.sum_card_representedSet_mul_le θ₁ θ₂ θ₃
  have hPA := EA.card_candidates_mul_le θ₁
  have hPB := EB.card_candidates_mul_le θ₁
  have heA := EA.card_endsAt_mul_le_one θ₁
  have heB := EB.card_endsAt_mul_le_one θ₁
  set μ := min θ₂ θ₃
  set SA : 𝕜 := ∑ a ∈ EA.candidates θ₁, ((EA.representedSet θ₁ θ₂ θ₃ a).card : 𝕜)
  set SB : 𝕜 := ∑ b ∈ EB.candidates θ₁, ((EB.representedSet θ₁ θ₂ θ₃ b).card : 𝕜)
  set PA : 𝕜 := ((EA.candidates θ₁).card : 𝕜)
  set PB : 𝕜 := ((EB.candidates θ₁).card : 𝕜)
  set n : 𝕜 := (sA.length : 𝕜)
  set m : 𝕜 := (sB.length : 𝕜)
  have hSA0 : 0 ≤ SA := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hSB0 : 0 ≤ SB := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hPA0 : 0 ≤ PA := Nat.cast_nonneg _
  have hPB0 : 0 ≤ PB := Nat.cast_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hterm : ∀ i k,
      (3 + ((EA.endsAt θ₁ i).card : 𝕜) * (EB.endsAt θ₁ k).card) * θ₁ ^ 2 ≤ 4 := by
    intro i k
    have hp := mul_le_mul (heA i) (heB k) (mul_nonneg (Nat.cast_nonneg _) hθ0) zero_le_one
    have hθ2 : θ₁ ^ 2 ≤ 1 := pow_le_one₀ hθ0 h₁.2
    nlinarith
  have hterm1 : ∀ i, (1 + ((EA.endsAt θ₁ i).card : 𝕜)) * θ₁ ≤ 2 := fun i => by
    nlinarith [heA i, h₁.2]
  have hterm1' : ∀ k, (1 + ((EB.endsAt θ₁ k).card : 𝕜)) * θ₁ ≤ 2 := fun k => by
    nlinarith [heB k, h₁.2]
  have hW1 : (∑ a ∈ EA.candidates θ₁, ∑ b ∈ EB.candidates θ₁,
      ∑ i ∈ EA.representedSet θ₁ θ₂ θ₃ a, ∑ k ∈ EB.representedSet θ₁ θ₂ θ₃ b,
        (3 + ((EA.endsAt θ₁ i).card : 𝕜) * (EB.endsAt θ₁ k).card)) * θ₁ ^ 2 ≤
      4 * (SA * SB) := by
    rw [sum_mul_sum, mul_sum]
    refine sum_mul_le_sum _ _ _ _ fun a _ => ?_
    rw [mul_sum]
    refine sum_mul_le_sum _ _ _ _ fun b _ => ?_
    exact sum_sum_mul_le _ _ _ _ _ fun i _ k _ => hterm i k
  have hW2 : (∑ i ∈ range sA.length, ∑ k ∈ range sB.length,
      (3 + ((EA.endsAt θ₁ i).card : 𝕜) * (EB.endsAt θ₁ k).card)) * θ₁ ^ 2 ≤ 4 * (n * m) := by
    have := sum_sum_mul_le (range sA.length) (range sB.length) _ _ _ fun i _ k _ => hterm i k
    simpa [n, m] using this
  have hW4 : (∑ a ∈ EA.candidates θ₁, ∑ b ∈ EB.candidates θ₁,
      ((∑ i ∈ EA.representedSet θ₁ θ₂ θ₃ a, (1 + ((EA.endsAt θ₁ i).card : 𝕜))) +
        ∑ k ∈ EB.representedSet θ₁ θ₂ θ₃ b, (1 + ((EB.endsAt θ₁ k).card : 𝕜)))) * θ₁ ≤
      2 * (PB * SA + PA * SB) := by
    have hrw : 2 * (PB * SA + PA * SB) = ∑ a ∈ EA.candidates θ₁, ∑ b ∈ EB.candidates θ₁,
        (2 * ((EA.representedSet θ₁ θ₂ θ₃ a).card : 𝕜) +
          2 * ((EB.representedSet θ₁ θ₂ θ₃ b).card : 𝕜)) := by
      rw [sum_sum_add]
      simp only [← mul_sum]
      ring
    rw [hrw]
    refine sum_mul_le_sum _ _ _ _ fun a _ => ?_
    refine sum_mul_le_sum _ _ _ _ fun b _ => ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ _i ∈ EA.representedSet θ₁ θ₂ θ₃ a, (2 : 𝕜) :=
            sum_mul_le_sum _ _ _ _ fun i _ => hterm1 i
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    · calc _ ≤ ∑ _k ∈ EB.representedSet θ₁ θ₂ θ₃ b, (2 : 𝕜) :=
            sum_mul_le_sum _ _ _ _ fun k _ => hterm1' k
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hcast : (caseCount EA EB θ₁ θ₂ θ₃ : 𝕜) =
      (∑ a ∈ EA.candidates θ₁, ∑ b ∈ EB.candidates θ₁,
        ∑ i ∈ EA.representedSet θ₁ θ₂ θ₃ a, ∑ k ∈ EB.representedSet θ₁ θ₂ θ₃ b,
          (3 + ((EA.endsAt θ₁ i).card : 𝕜) * (EB.endsAt θ₁ k).card)) +
      (∑ i ∈ range sA.length, ∑ k ∈ range sB.length,
        (3 + ((EA.endsAt θ₁ i).card : 𝕜) * (EB.endsAt θ₁ k).card)) +
      3 * (PA * PB) +
      ∑ a ∈ EA.candidates θ₁, ∑ b ∈ EB.candidates θ₁,
        ((∑ i ∈ EA.representedSet θ₁ θ₂ θ₃ a, (1 + ((EA.endsAt θ₁ i).card : 𝕜))) +
          ∑ k ∈ EB.representedSet θ₁ θ₂ θ₃ b, (1 + ((EB.endsAt θ₁ k).card : 𝕜))) := by
    simp only [caseCount]
    push_cast
    rfl
  rw [hcast]
  set W1 := (∑ a ∈ EA.candidates θ₁, ∑ b ∈ EB.candidates θ₁,
        ∑ i ∈ EA.representedSet θ₁ θ₂ θ₃ a, ∑ k ∈ EB.representedSet θ₁ θ₂ θ₃ b,
          (3 + ((EA.endsAt θ₁ i).card : 𝕜) * (EB.endsAt θ₁ k).card))
  set W2 := (∑ i ∈ range sA.length, ∑ k ∈ range sB.length,
        (3 + ((EA.endsAt θ₁ i).card : 𝕜) * (EB.endsAt θ₁ k).card))
  set W4 := ∑ a ∈ EA.candidates θ₁, ∑ b ∈ EB.candidates θ₁,
        ((∑ i ∈ EA.representedSet θ₁ θ₂ θ₃ a, (1 + ((EA.endsAt θ₁ i).card : 𝕜))) +
          ∑ k ∈ EB.representedSet θ₁ θ₂ θ₃ b, (1 + ((EB.endsAt θ₁ k).card : 𝕜)))
  have hμ2 : μ ^ 2 ≤ 1 := pow_le_one₀ hμ0 hμ1
  have hθ2 : θ₁ ^ 2 ≤ 1 := pow_le_one₀ hθ0 h₁.2
  have hW10 : 0 ≤ W1 * θ₁ ^ 2 := by
    have : 0 ≤ W1 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by positivity
    positivity
  have hW40 : 0 ≤ W4 := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    add_nonneg (sum_nonneg fun _ _ => by positivity) (sum_nonneg fun _ _ => by positivity)
  have f1 : W1 * (θ₁ ^ 2 * μ ^ 2) ≤ 4 * (n * m) := by
    have hp := mul_le_mul hSA hSB (mul_nonneg hSB0 hμ0) hn0
    calc W1 * (θ₁ ^ 2 * μ ^ 2) = (W1 * θ₁ ^ 2) * μ ^ 2 := by ring
      _ ≤ 4 * (SA * SB) * μ ^ 2 := mul_le_mul_of_nonneg_right hW1 (by positivity)
      _ = 4 * ((SA * μ) * (SB * μ)) := by ring
      _ ≤ 4 * (n * m) := by nlinarith
  have f2 : W2 * (θ₁ ^ 2 * μ ^ 2) ≤ 4 * (n * m) := by
    have hW20 : 0 ≤ W2 * θ₁ ^ 2 := by
      have : 0 ≤ W2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
      positivity
    calc W2 * (θ₁ ^ 2 * μ ^ 2) = (W2 * θ₁ ^ 2) * μ ^ 2 := by ring
      _ ≤ W2 * θ₁ ^ 2 := mul_le_of_le_one_right hW20 hμ2
      _ ≤ 4 * (n * m) := hW2
  have f3 : 3 * (PA * PB) * (θ₁ ^ 2 * μ ^ 2) ≤ 3 * (n * m) := by
    have hp := mul_le_mul hPA hPB (mul_nonneg hPB0 hθ0) hn0
    have h0 : 0 ≤ PA * θ₁ * (PB * θ₁) := by positivity
    calc 3 * (PA * PB) * (θ₁ ^ 2 * μ ^ 2) = 3 * ((PA * θ₁ * (PB * θ₁)) * μ ^ 2) := by ring
      _ ≤ 3 * (PA * θ₁ * (PB * θ₁)) := by nlinarith [mul_le_of_le_one_right h0 hμ2]
      _ ≤ 3 * (n * m) := by nlinarith
  have f4 : W4 * (θ₁ ^ 2 * μ ^ 2) ≤ 4 * (n * m) := by
    have hpB := mul_le_mul hPB hSA (mul_nonneg hSA0 hμ0) hm0
    have hpA := mul_le_mul hPA hSB (mul_nonneg hSB0 hμ0) hn0
    have h0B : 0 ≤ PB * θ₁ * (SA * μ) := by positivity
    have h0A : 0 ≤ PA * θ₁ * (SB * μ) := by positivity
    calc W4 * (θ₁ ^ 2 * μ ^ 2) = (W4 * θ₁) * (θ₁ * μ ^ 2) := by ring
      _ ≤ 2 * (PB * SA + PA * SB) * (θ₁ * μ ^ 2) :=
          mul_le_mul_of_nonneg_right hW4 (by positivity)
      _ = 2 * ((PB * θ₁ * (SA * μ)) * μ + (PA * θ₁ * (SB * μ)) * μ) := by ring
      _ ≤ 2 * ((PB * θ₁ * (SA * μ)) + (PA * θ₁ * (SB * μ))) := by
          nlinarith [mul_le_of_le_one_right h0B hμ1, mul_le_of_le_one_right h0A hμ1]
      _ ≤ 4 * (n * m) := by nlinarith
  rw [add_mul, add_mul, add_mul]
  linarith

end Complexity


/-! ### The lightweight score and optimization target -/

/-- **Lightweight SPARSE score.** The scoring data of Equation (1): an energy-like weight for every
base pair of each sequence, a similarity score for every aligned pair of positions, and one score
for each inserted or deleted position.

Source: S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous
alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015),
doi:10.1093/bioinformatics/btv185, Section 2.1.1, Equation (1). -/
structure ScoreModel (R : Type*) where
  /-- Energy-like score `Ψᴬ` of a base pair in the first sequence. -/
  pairA : ℕ × ℕ → R
  /-- Energy-like score `Ψᴮ` of a base pair in the second sequence. -/
  pairB : ℕ × ℕ → R
  /-- Similarity score `σ` of two aligned positions. -/
  baseSimilarity : ℕ → ℕ → R
  /-- Gap score `γ`, used once for every inserted or deleted position. -/
  gap : R

/-- **Number of insertions and deletions.** An alignment with `|Al|` matched position pairs between
sequences of lengths `n` and `m` has `n + m - 2 |Al|` unmatched positions. This definition is used
with `IsAlignment n m Al`, which makes the subtraction exact rather than truncated.

Source: Will et al., doi:10.1093/bioinformatics/btv185, Section 2.1.1, Equation (1), where this is
`N_indel`. -/
def indelCount (n m : ℕ) (Al : Finset (ℕ × ℕ)) : ℕ :=
  n + m - 2 * Al.card

/-- **Score of a structure alignment triple.** The sum of the energy-like weights of the base pairs
in `S` and `T`, the similarities of the matched positions in `Al`, and one gap score for every
unmatched position.

Source: Will et al., doi:10.1093/bioinformatics/btv185, Section 2.1.1, Equation (1). -/
def tripleScore {R : Type*} [AddCommMonoid R] (score : ScoreModel R) (n m : ℕ)
    (S T Al : Finset (ℕ × ℕ)) : R :=
  (∑ a ∈ S, score.pairA a) + (∑ b ∈ T, score.pairB b) +
    (∑ e ∈ Al, score.baseSimilarity e.1 e.2) + indelCount n m Al • score.gap

/-- **SPARSE algorithm result.** The structure alignment triple recovered after filling the dynamic
programming tables. Correctness is stated separately; it is not an assumption carried by this
record.

Source: derived here as a carrier for the output of Will et al.,
doi:10.1093/bioinformatics/btv185, Section 3.3.3, Theorem 1. -/
structure Result where
  /-- Structure predicted for the first sequence. -/
  structureA : Finset (ℕ × ℕ)
  /-- Structure predicted for the second sequence. -/
  structureB : Finset (ℕ × ℕ)
  /-- Alignment predicted between the two sequences. -/
  alignment : Finset (ℕ × ℕ)

/-- **Finite SPARSE recurrence tables.** `d` stores the best score inside candidate closing pairs.
The internal `M` tables are the derived `recurrenceLoopTable`; `insertA` and `insertB` use
`WithBot R`; the bottom boundary is derived here as the representation of an impossible
whole-loop insertion or deletion state. This record contains only table data; the recurrence
equations are the separate predicate `SatisfiesRecurrence`.

Source: Will et al., doi:10.1093/bioinformatics/btv185, Section 3.2, Figure 2, and Section 3.3.1. -/
structure RecurrenceTables (R : Type*) where
  /-- Score table `D(a, b)`. -/
  d : (ℕ × ℕ) → (ℕ × ℕ) → R
  /-- Stored whole-loop deletion entries `I_A^{ab}(a.1 + x)`, indexed by offset `x`. -/
  insertA : (ℕ × ℕ) → (ℕ × ℕ) → ℕ → WithBot R
  /-- Stored whole-loop insertion entries `I_B^{ab}(b.1 + y)`, indexed by offset `y`. -/
  insertB : (ℕ × ℕ) → (ℕ × ℕ) → ℕ → WithBot R

/-- **Score of matching two candidate pairs.** This is the contribution used by the
pair-match case: the optimal score inside the two pairs, both pair weights, and the similarities of
both matched ends.
The endpoint correction is derived here from Equation (1); the printed recursion uses the enclosing
pair's endpoint names where the nested pair's endpoints are required.

Source: Will et al., doi:10.1093/bioinformatics/btv185, Section 2.1.1, Equation (1), and
Section 3.2, the pair-match case of the `M` recursion. -/
def pairMatchScore {R : Type*} [Add R] (score : ScoreModel R) (tables : RecurrenceTables R)
    (a b : ℕ × ℕ) : R :=
  tables.d a b + score.pairA a + score.pairB b +
    score.baseSimilarity a.1 b.1 + score.baseSimilarity a.2 b.2

/-- **Admissible internal-pair recursion case.** A candidate pair ending at `right` may be predicted
inside `outer` only when it is strictly nested and its probability of lying in that loop meets (C3).
This condition is shared by the matched-pair and whole-loop insertion/deletion cases.

Source: Will et al., doi:10.1093/bioinformatics/btv185, Section 3.3.1, Definition 2 (C1), (C3),
and the paragraph following Definition 2. -/
def IsInternalPairCase {B : Type*} {pair : B → B → Prop} {h : ℕ} {s : List B}
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] (E : Ensemble pair h s 𝕜) (θ₁ θ₃ : 𝕜)
    (outer inner : ℕ × ℕ) (right : ℕ) : Prop :=
  inner ∈ E.candidates θ₁ ∧ outer.1 < inner.1 ∧ inner.2 = right ∧ right < outer.2 ∧
    θ₃ ≤ E.innerProb (some outer) inner

/-- Admissibility of an internal-pair case is decidable from the finite candidate set and ordered
probabilities.

Source: derived from Will et al., doi:10.1093/bioinformatics/btv185, Section 3.3.1,
Definition 2 (C1), (C3). -/
instance {B : Type*} {pair : B → B → Prop} {h : ℕ} {s : List B}
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] (E : Ensemble pair h s 𝕜) (θ₁ θ₃ : 𝕜)
    (outer inner : ℕ × ℕ) (right : ℕ) :
    Decidable (IsInternalPairCase E θ₁ θ₃ outer inner right) := by
  unfold IsInternalPairCase
  infer_instance

/-- **Internal SPARSE loop table generated by `D`.** This is the `M^{ab}` recurrence with base
matches gated by (C2), pair matches gated by (C1) and (C3), and matched-pair scores supplied by `D`.
It reuses `sparseLoopTable`, so unrepresented entries have the predecessor value of Lemma 1 rather
than a second, parallel encoding of the recursion.

Source: Will et al., doi:10.1093/bioinformatics/btv185, Section 3.2 and Section 3.3.1. -/
def recurrenceLoopTable {B B' : Type*} {pairA : B → B → Prop} {hA : ℕ} {sA : List B}
    {pairB : B' → B' → Prop} {hB : ℕ} {sB : List B'} {𝕜 R : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup R] [LinearOrder R]
    (EA : Ensemble pairA hA sA 𝕜) (EB : Ensemble pairB hB sB 𝕜)
    (θ₁ θ₂ θ₃ : 𝕜) (score : ScoreModel R) (tables : RecurrenceTables R)
    (a b : ℕ × ℕ) : ℕ → ℕ → R :=
  sparseLoopTable EA EB θ₁ θ₂ θ₃ score.baseSimilarity score.gap
    (pairMatchScore score tables) a b

/-- **Value of a stored or skipped whole-loop deletion entry.** At a represented offset this reads
the stored `I_A` entry; at an unrepresented offset it reads the predecessor and adds the intervening
gap scores. Offset `0` is the impossible boundary value.

Source: derived from Will et al., doi:10.1093/bioinformatics/btv185, Section 3.2, the `I_A`
recursion, and Section 3.3.2, Definition 3 and Lemma 1. -/
def wholeLoopDeleteValue {B : Type*} {pairA : B → B → Prop} {hA : ℕ} {sA : List B}
    {𝕜 R : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup R] [LinearOrder R]
    (EA : Ensemble pairA hA sA 𝕜) (θ₁ θ₂ θ₃ : 𝕜) (score : ScoreModel R)
    (tables : RecurrenceTables R) (a b : ℕ × ℕ) (x : ℕ) : WithBot R := by
  classical
  let p := predecessor (fun y => EA.IsRepresented θ₁ θ₂ θ₃ a (a.1 + y)) x
  exact tables.insertA a b p + ↑((x - p) • score.gap)

/-- **Value of a stored or skipped whole-loop insertion entry.** At a represented offset this reads
the stored `I_B` entry; at an unrepresented offset it reads the predecessor and adds the intervening
gap scores. Offset `0` is the impossible boundary value.

Source: derived from Will et al., doi:10.1093/bioinformatics/btv185, Section 3.2, the `I_B`
recursion, and Section 3.3.2, Definition 3 and Lemma 1. -/
def wholeLoopInsertValue {B' : Type*} {pairB : B' → B' → Prop} {hB : ℕ} {sB : List B'}
    {𝕜 R : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup R] [LinearOrder R]
    (EB : Ensemble pairB hB sB 𝕜) (θ₁ θ₂ θ₃ : 𝕜) (score : ScoreModel R)
    (tables : RecurrenceTables R) (a b : ℕ × ℕ) (y : ℕ) : WithBot R := by
  classical
  let p := predecessor (fun x => EB.IsRepresented θ₁ θ₂ θ₃ b (b.1 + x)) y
  exact tables.insertB a b p + ↑((y - p) • score.gap)

/-- **External-loop SPARSE table.** The pseudo-pair matrix `M^{aψ bψ}` uses the same deletion,
insertion, base-match, and candidate-pair-match cases as `M`, but the theoretical sparse space does
not impose (C2) or (C3) on external elements. Indices are prefix lengths: a diagonal at `(x,y)`
matches positions `x-1` and `y-1`, and a pair case ending there uses candidate pairs
`(u,x-1)` and `(v,y-1)`.

Source: Will et al., doi:10.1093/bioinformatics/btv185, Section 3.2; Section 3.3.1, Definition 2 and
the paragraph immediately following it; and Section 3.3.3, proof of Theorem 1. -/
def externalLoopTable {B B' : Type*} {pairA : B → B → Prop} {hA : ℕ} {sA : List B}
    {pairB : B' → B' → Prop} {hB : ℕ} {sB : List B'} {𝕜 R : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup R] [LinearOrder R]
    (EA : Ensemble pairA hA sA 𝕜) (EB : Ensemble pairB hB sB 𝕜) (θ₁ : 𝕜)
    (σ : ℕ → ℕ → R) (γ : R) (pairScore : (ℕ × ℕ) → (ℕ × ℕ) → R) : ℕ → ℕ → R :=
  loopTable γ
    (fun x y => if x ≤ sA.length ∧ y ≤ sB.length then some (σ (x - 1) (y - 1)) else none)
    (fun u v x y => if x ≤ sA.length ∧ y ≤ sB.length ∧
        (u, x - 1) ∈ EA.candidates θ₁ ∧ (v, y - 1) ∈ EB.candidates θ₁ then
      some (pairScore (u, x - 1) (v, y - 1)) else none)

/-- **Charged resources of one SPARSE run.** The two coordinates count stored dynamic-programming
entries and evaluated recursion cases. They are the operational quantities bounded by Theorem 1,
not correctness assumptions carried by the returned result.

Source: derived here from Will et al., doi:10.1093/bioinformatics/btv185, Section 3.3.3, proof of
Theorem 1. -/
structure ResourceCount where
  /-- Number of stored entries. -/
  storedEntries : ℕ
  /-- Number of evaluated recursion cases. -/
  evaluatedCases : ℕ

/-- Resource charges compose coordinatewise when timed computations are sequenced.

Source: derived here for the `TimeM` cost model of Will et al.,
doi:10.1093/bioinformatics/btv185, Section 3.3.3. -/
instance : Add ResourceCount where
  add x y := ⟨x.storedEntries + y.storedEntries, x.evaluatedCases + y.evaluatedCases⟩

/-- A pure timed computation stores no entries and evaluates no recursion cases.

Source: derived here for the `TimeM` cost model of Will et al.,
doi:10.1093/bioinformatics/btv185, Section 3.3.3. -/
instance : Zero ResourceCount where
  zero := ⟨0, 0⟩

/-- **One SPARSE computation result.** The finite recurrence tables and the recovered structure
alignment. Correctness and resource usage are stated separately; this carrier has no proof fields.

Source: derived here to package the algorithm and output specified by Will et al.,
doi:10.1093/bioinformatics/btv185, Sections 3.2–3.3.3. -/
structure Computation (R : Type*) where
  /-- The filled finite `D`, `I_A`, and `I_B` tables; the `M` tables are derived from `D`. -/
  tables : RecurrenceTables R
  /-- The recovered structure-alignment triple. -/
  result : Result

/-- **The SPARSE recurrence.** Internal loop matrices are exactly `recurrenceLoopTable`, hence their
base and pair cases enforce (C2) and (C3). Whole-loop insertion/deletion starts at `⊥`; at each
represented position it is the greatest predecessor or nested-pair alternative. `D(a,b)` is the
greatest of the final internal-loop, whole-loop deletion, and whole-loop insertion alternatives.
The external-loop matrix is `externalLoopTable` and is tied to the recovered result in the deferred
correctness theorem.

Source: Will et al., doi:10.1093/bioinformatics/btv185, Section 2.1.1, Equation (1); Section 3.2,
Figure 2; Section 3.3.1, Definition 2; and Section 3.3.2, Definition 3 and Lemma 1. -/
def SatisfiesRecurrence {B B' : Type*} {pairA : B → B → Prop} {hA : ℕ} {sA : List B}
    {pairB : B' → B' → Prop} {hB : ℕ} {sB : List B'} {𝕜 R : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup R] [LinearOrder R]
    (EA : Ensemble pairA hA sA 𝕜) (EB : Ensemble pairB hB sB 𝕜)
    (θ₁ θ₂ θ₃ : 𝕜) (score : ScoreModel R) (tables : RecurrenceTables R) : Prop :=
  (∀ a ∈ EA.candidates θ₁, ∀ b ∈ EB.candidates θ₁,
      tables.insertA a b 0 = ⊥ ∧ tables.insertB a b 0 = ⊥) ∧
    (∀ a ∈ EA.candidates θ₁, ∀ b ∈ EB.candidates θ₁, ∀ x,
      EA.IsRepresented θ₁ θ₂ θ₃ a (a.1 + x) →
      IsGreatest
        {v : WithBot R |
          v = wholeLoopDeleteValue EA θ₁ θ₂ θ₃ score tables a b (x - 1) + ↑score.gap ∨
          ∃ a₁, IsInternalPairCase EA θ₁ θ₃ a a₁ (a.1 + x) ∧
            v = ↑((a₁.1 - a.1 + 1) • score.gap + tables.d a₁ b + score.pairA a₁)}
        (tables.insertA a b x)) ∧
    (∀ a ∈ EA.candidates θ₁, ∀ b ∈ EB.candidates θ₁, ∀ y,
      EB.IsRepresented θ₁ θ₂ θ₃ b (b.1 + y) →
      IsGreatest
        {v : WithBot R |
          v = wholeLoopInsertValue EB θ₁ θ₂ θ₃ score tables a b (y - 1) + ↑score.gap ∨
          ∃ b₁, IsInternalPairCase EB θ₁ θ₃ b b₁ (b.1 + y) ∧
            v = ↑((b₁.1 - b.1 + 1) • score.gap + tables.d a b₁ + score.pairB b₁)}
        (tables.insertB a b y)) ∧
    ∀ a ∈ EA.candidates θ₁, ∀ b ∈ EB.candidates θ₁,
      IsGreatest
        {v : WithBot R |
          v = ↑(recurrenceLoopTable EA EB θ₁ θ₂ θ₃ score tables a b
            (a.2 - a.1 - 1) (b.2 - b.1 - 1)) ∨
          v = wholeLoopDeleteValue EA θ₁ θ₂ θ₃ score tables a b (a.2 - a.1 - 1) ∨
          v = wholeLoopInsertValue EB θ₁ θ₂ θ₃ score tables a b (b.2 - b.1 - 1)}
        (↑(tables.d a b) : WithBot R)

/-- **Optimal sparse result.** The result is a sparse structure alignment triple and no sparse
triple has a larger lightweight score.

Source: Will et al., doi:10.1093/bioinformatics/btv185, Section 3.3.1 and Section 3.3.3, Theorem 1;
this predicate packages the source's phrase "optimizes the folding and alignment score in the sparse
structure and alignment space" using `IsSparse` and Equation (1). -/
def IsBestSparse {B B' : Type*} {pairA : B → B → Prop} {hA : ℕ} {sA : List B}
    {pairB : B' → B' → Prop} {hB : ℕ} {sB : List B'} {𝕜 R : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [AddCommMonoid R] [LE R]
    (EA : Ensemble pairA hA sA 𝕜) (EB : Ensemble pairB hB sB 𝕜)
    (θ₁ θ₂ θ₃ : 𝕜) (score : ScoreModel R) (out : Result) : Prop :=
  IsSparse EA EB θ₁ θ₂ θ₃ out.structureA out.structureB out.alignment ∧
    ∀ S T Al, IsSparse EA EB θ₁ θ₂ θ₃ S T Al →
      tripleScore score sA.length sB.length S T Al ≤
        tripleScore score sA.length sB.length out.structureA out.structureB out.alignment

end Cslib.Bioinformatics.RNA.SparseSankoff
