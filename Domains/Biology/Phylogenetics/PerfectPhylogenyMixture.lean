/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Perfect phylogeny mixture and the sum condition

Let `F = (f_{i,j})` in `[0,1]^{n x m}` record, for each of `n` samples, the
fraction of genomes carrying each of `m` mutations. Under the infinite-sites
assumption a clone matrix `B` in `{0,1}^{(m+1) x m}` comes from a rooted clone
tree `S` on vertices `{0, …, m}`, and a mixture matrix `U` in `[0,1]^{n x (m+1)}`
has rows summing to `1`. The PPM problem asks for a factorization `F = UB`. The
ancestry graph `G` of `F` has an edge `(j, j')` iff `j = 0` or every row satisfies
`f_{i,j} >= f_{i,j'}`. `F` admits a solution iff `G` has a spanning arborescence
`H` rooted at `0` satisfying the sum condition
`f_{i,j} >= ∑_{j' in δ⁺_H(j)} f_{i,j'}` (with `f_{i,0} := 1`); `H` is then the
clone tree determining `B`. The proof inverts the reachability matrix by subtracting
child frequencies, using the unique-parent property of the rooted tree.

## References

* P. Sashittal, V. Chen, A. Pasarkar, B. J. Raphael, "Joint inference of cell
  lineage and mitochondrial evolution from single-cell sequencing data",
  Bioinformatics (2024), Sections 2-3,
  <https://doi.org/10.1093/bioinformatics/btae231>.
-/

@[expose] public section

namespace WantedExt.Biology.PerfectPhylogenyMixtureWanted

open scoped BigOperators

/-- The frequency matrix `F` extended by `f_{i,0} := 1`: `extFreq F i 0 = 1` and
`extFreq F i j.succ = F i j`. -/
def extFreq {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    Fin (m + 1) → ℝ :=
  Fin.cases 1 (fun j => F i j)

/-- The **ancestry graph** `G` of `F`: vertices `{0, …, m}`, with an edge `(j, j')`
iff `j = 0` or `f_{i,j} ≥ f_{i,j'}` for every row `i` (with `f_{i,0} := 1`). -/
def AncestryGraph {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ) :
    Fin (m + 1) → Fin (m + 1) → Prop :=
  fun j j' => j = 0 ∨ ∀ i, extFreq F i j' ≤ extFreq F i j

/-- The children `δ⁺_H(j)` of `j` in `H`. -/
noncomputable def children {m : ℕ} (H : Fin (m + 1) → Fin (m + 1) → Prop)
    (j : Fin (m + 1)) : Finset (Fin (m + 1)) :=
  letI := Classical.propDecidable
  Finset.univ.filter (fun j' => H j j')

/-- The **sum condition**: `f_{i,j} ≥ ∑_{j' ∈ δ⁺_H(j)} f_{i,j'}` for all rows `i`
and vertices `j` (with `f_{i,0} := 1`). -/
def SumCondition {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ)
    (H : Fin (m + 1) → Fin (m + 1) → Prop) : Prop :=
  ∀ i j, ∑ j' ∈ children H j, extFreq F i j' ≤ extFreq F i j

/-- A **mixture matrix** `U`: entries in `[0,1]` with rows summing to `1`. -/
def IsMixtureMatrix {n m : ℕ} (U : Matrix (Fin n) (Fin (m + 1)) ℝ) : Prop :=
  (∀ i j, 0 ≤ U i j ∧ U i j ≤ 1) ∧ ∀ i, ∑ j, U i j = 1

/-- The **clone matrix** `B` determined by `H`: clone `ℓ` carries mutation `j` iff
the vertex of `j` lies on the root-to-`ℓ` path, i.e. reaches `ℓ` in `H`. The edge
into vertex `j` is labelled by mutation `j`. -/
noncomputable def cloneMatrix {m : ℕ} (H : Fin (m + 1) → Fin (m + 1) → Prop) :
    Matrix (Fin (m + 1)) (Fin m) ℝ :=
  fun ℓ j =>
    letI := Classical.propDecidable
    if Relation.ReflTransGen H j.succ ℓ then 1 else 0

/-- `F` **admits a solution to the PPM problem**: a factorization `F = UB` with a
mixture matrix `U` and the clone matrix `B` of a clone tree `S` (a rooted tree at `0`,
`Digraph.IsRootedTree`). -/
def AdmitsPPMSolution {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ (U : Matrix (Fin n) (Fin (m + 1)) ℝ)
    (S : Fin (m + 1) → Fin (m + 1) → Prop),
    IsMixtureMatrix U ∧ ({ Adj := S } : Digraph (Fin (m + 1))).IsRootedTree 0 ∧
      F = U * cloneMatrix S

private noncomputable def reachMatrix {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → Prop) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := by
  classical
  exact Matrix.of fun a b => if Relation.ReflTransGen H b a then 1 else 0

private noncomputable def differenceMatrix {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → Prop) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := by
  classical
  exact (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
    Matrix.of (fun a b => if H b a then 1 else 0)

private theorem reach_root {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → Prop)
    (hH : ({ Adj := H } : Digraph (Fin (m + 1))).IsRootedTree 0)
    (b : Fin (m + 1)) : Relation.ReflTransGen H b 0 ↔ b = 0 := by
  constructor
  · intro h
    rcases h.cases_tail with h | ⟨p, _, hp⟩
    · exact h.symm
    · exact (hH.2.1 p hp).elim
  · rintro rfl
    exact .refl

private theorem reach_parent {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → Prop)
    (hH : ({ Adj := H } : Digraph (Fin (m + 1))).IsRootedTree 0)
    (a p b : Fin (m + 1)) (ha : a ≠ 0) (hp : H p a) :
    Relation.ReflTransGen H b a ↔ a = b ∨ Relation.ReflTransGen H b p := by
  obtain ⟨q, _, hq⟩ := hH.2.2.1 a ha
  constructor
  · intro h
    rcases h.cases_tail with h | ⟨k, hk, hka⟩
    · exact Or.inl h
    · have hkp : k = p := (hq k hka).trans (hq p hp).symm
      exact Or.inr (hkp ▸ hk)
  · rintro (rfl | h)
    · exact .refl
    · exact h.tail hp

private theorem difference_mul_reach {m : ℕ}
    (H : Fin (m + 1) → Fin (m + 1) → Prop)
    (hH : ({ Adj := H } : Digraph (Fin (m + 1))).IsRootedTree 0) :
    differenceMatrix H * reachMatrix H = 1 := by
  classical
  ext a b
  rw [differenceMatrix, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply,
    Matrix.mul_apply]
  simp only [Matrix.of_apply]
  by_cases ha : a = 0
  · subst a
    have hroot : ∀ k, ¬ H k 0 := hH.2.1
    simp [reachMatrix, reach_root H hH, hroot, Matrix.one_apply, eq_comm]
  · obtain ⟨p, hp, huniq⟩ := hH.2.2.1 a ha
    change H p a at hp
    change ∀ k, H k a → k = p at huniq
    have hs : (∑ k, (if H k a then (1 : ℝ) else 0) * reachMatrix H k b) =
        reachMatrix H p b := by
      rw [Finset.sum_eq_single p]
      · simp [hp]
      · intro k _ hkp
        have hk : ¬ H k a := fun hk => hkp (huniq k hk)
        simp [hk]
      · simp
    rw [hs]
    have hnot : ¬ Relation.ReflTransGen H a p :=
      fun h => hH.1 a (Relation.TransGen.tail' h hp)
    by_cases hab : a = b
    · subst b
      simp [reachMatrix, Relation.ReflTransGen.refl, hnot]
    · have hr := reach_parent H hH a p b ha hp
      simp only [hab, false_or] at hr
      simp [reachMatrix, hr, hab]

private theorem difference_apply {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ)
    (H : Fin (m + 1) → Fin (m + 1) → Prop) (i : Fin n) (j : Fin (m + 1)) :
    (Matrix.of (extFreq F) * differenceMatrix H) i j =
      extFreq F i j - ∑ k ∈ children H j, extFreq F i k := by
  classical
  rw [differenceMatrix, Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, children, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

private theorem extFreq_bounds {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ)
    (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1) (i : Fin n) (j : Fin (m + 1)) :
    0 ≤ extFreq F i j ∧ extFreq F i j ≤ 1 := by
  cases j using Fin.cases with
  | zero => simp [extFreq]
  | succ j => exact hF i j

private theorem ancestry_of_sum {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ)
    (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1)
    (H : Fin (m + 1) → Fin (m + 1) → Prop) (hs : SumCondition F H) :
    ∀ j k, H j k → AncestryGraph F j k := by
  classical
  intro j k hjk
  right
  intro i
  exact (Finset.single_le_sum (fun l _ => (extFreq_bounds F hF i l).1)
    (by simp [children, hjk])).trans (hs i j)

private theorem solution_of_sum {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ)
    (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1)
    (H : Fin (m + 1) → Fin (m + 1) → Prop)
    (hH : ({ Adj := H } : Digraph (Fin (m + 1))).IsRootedTree 0)
    (hs : SumCondition F H) :
    ∃ U, IsMixtureMatrix U ∧ F = U * cloneMatrix H := by
  classical
  let U := Matrix.of (extFreq F) * differenceMatrix H
  have hUC : U * reachMatrix H = Matrix.of (extFreq F) := by
    dsimp [U]
    rw [Matrix.mul_assoc, difference_mul_reach H hH, Matrix.mul_one]
  have hr : ∀ j, Relation.ReflTransGen H 0 j := hH.2.2.2
  refine ⟨U, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    change (0 ≤ (Matrix.of (extFreq F) * differenceMatrix H) i j) ∧
      (Matrix.of (extFreq F) * differenceMatrix H) i j ≤ 1
    rw [difference_apply]
    refine ⟨sub_nonneg.mpr (hs i j), ?_⟩
    exact (sub_le_self _ (Finset.sum_nonneg fun k _ =>
      (extFreq_bounds F hF i k).1)).trans (extFreq_bounds F hF i j).2
  · intro i
    simpa [Matrix.mul_apply, reachMatrix, hr, extFreq] using
      congrArg (fun M => M i 0) hUC
  · ext i j
    simpa [Matrix.mul_apply, reachMatrix, cloneMatrix, extFreq] using
      (congrArg (fun M => M i j.succ) hUC).symm

private theorem sum_of_solution {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin (m + 1)) ℝ) (hU : IsMixtureMatrix U)
    (H : Fin (m + 1) → Fin (m + 1) → Prop)
    (hH : ({ Adj := H } : Digraph (Fin (m + 1))).IsRootedTree 0)
    (hF : F = U * cloneMatrix H) : SumCondition F H := by
  classical
  have hr : ∀ j, Relation.ReflTransGen H 0 j := hH.2.2.2
  have hUC : U * reachMatrix H = Matrix.of (extFreq F) := by
    ext i j
    cases j using Fin.cases with
    | zero => simpa [Matrix.mul_apply, reachMatrix, hr, extFreq] using hU.2 i
    | succ j =>
        simpa [Matrix.mul_apply, reachMatrix, cloneMatrix, extFreq] using
          (congrArg (fun M => M i j) hF).symm
  have hCD : reachMatrix H * differenceMatrix H = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (difference_mul_reach H hH)
  have hUD : U = Matrix.of (extFreq F) * differenceMatrix H := by
    rw [← hUC, Matrix.mul_assoc, hCD, Matrix.mul_one]
  intro i j
  have hn := (hU.1 i j).1
  rw [hUD, difference_apply] at hn
  exact sub_nonneg.mp hn

/-- **Perfect phylogeny mixture and the sum condition**: For a real frequency matrix `F` with every
entry in `[0,1]`, `F` admits a solution to the PPM problem iff its ancestry graph `G` has a spanning
arborescence `H` rooted at `0` satisfying the sum condition. Moreover, such an `H`, with the edge
into vertex `j` labelled by mutation `j`, is the clone tree `S` determining `B`: there is a mixture
matrix `U` with `F = U * cloneMatrix H`.

Source: P. Sashittal, V. Chen, A. Pasarkar, B. J. Raphael, "Joint inference of cell lineage and
mitochondrial evolution from single-cell sequencing data", Bioinformatics (2024), §2, Problem 2.1
(called Problem 0.1 in §3), and §3, Theorem 1 and the following paragraph (restating the
characterization of El-Kebir et al. 2015), https://doi.org/10.1093/bioinformatics/btae231. Section 2
omits the wild-type clone from the matrices. Here its clone-matrix row is zero and its mixture
weight is the unused fraction in each sample, so the mixture rows sum to one. -/
public theorem perfectPhylogenyMixture_iff_sumCondition {n m : ℕ}
    (F : Matrix (Fin n) (Fin m) ℝ)
    (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1) :
    (AdmitsPPMSolution F ↔
      ∃ H, ({ Adj := H } : Digraph (Fin (m + 1))).IsRootedTree 0 ∧
        (∀ j j', H j j' → AncestryGraph F j j') ∧ SumCondition F H) ∧
    ∀ H, ({ Adj := H } : Digraph (Fin (m + 1))).IsRootedTree 0 →
      (∀ j j', H j j' → AncestryGraph F j j') → SumCondition F H →
      ∃ U, IsMixtureMatrix U ∧ F = U * cloneMatrix H
    := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨U, H, hU, hH, hfactor⟩
    have hs := sum_of_solution F U hU H hH hfactor
    exact ⟨H, hH, ancestry_of_sum F hF H hs, hs⟩
  · rintro ⟨H, hH, _, hs⟩
    obtain ⟨U, hU, hfactor⟩ := solution_of_sum F hF H hH hs
    exact ⟨U, H, hU, hH, hfactor⟩
  · intro H hH _ hs
    exact solution_of_sum F hF H hH hs

end WantedExt.Biology.PerfectPhylogenyMixtureWanted
