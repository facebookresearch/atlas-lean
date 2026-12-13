/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # The cost of stability for pooling covariance risk -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CovarianceCutSubsidy
open Finset

/-- **Stand-alone risk charge of a coalition.** A coalition of loss holders pays the
variance of its pooled losses when $W$ is their covariance matrix. All ordered pairs
inside the coalition contribute, so an off-diagonal covariance is counted twice.
Risk assessments are transferable real amounts and may be negative. The algebra also
makes sense for any symmetric table without positive semidefiniteness.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, tests an allocation
against coalition claims. The variance charges and split-pool assessments are defined here. -/
def charge {I : Type*} (W : I → I → ℝ) (S : Finset I) := ∑ i ∈ S,∑ j ∈ S, W i j

/-- **A mandated transfer across a worst risk split costs its full absolute value.**
Among finitely many accounts, choose a group $T$ maximizing the sum $m$ of covariances from it to
its complement,
with a named member on each side. An assessment must allocate the total pool charge
and bill $T$ its sum of covariance row charges plus a specified nonzero adjustment $d$.
Every coalition may complain if its bill exceeds its stand-alone charge by more than
$e$. The exact least feasible tolerance is $m+|d|$, strictly above $m$ in either transfer
direction. Redistributing just $d$ between the two named accounts already attains this
bound: spreading the transfer across more accounts cannot reduce the required tolerance.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, tests coalition
claims. The sharp cost of a prescribed cross-group transfer is proved here. -/
theorem cuts {I : Type*} [Fintype I] [DecidableEq I] (W : I → I → ℝ) (sym : ∀ i j, W i j = W j i) :
    let row := fun i => ∑ j, W i j
    let cut := fun S : Finset I => ∑ i ∈ S,∑ j ∈ Sᶜ, W i j
    let bill := fun (x : I → ℝ) (S : Finset I) => ∑ i ∈ S, x i
    ∀ T u v, u ∈ T → v ∉ T → (∀ S, cut S≤cut T) → ∀ d : ℝ, d≠0 →
      let good := fun e x => bill x univ=charge W univ ∧ bill x T=bill row T + d ∧
        ∀ S, bill x S≤charge W S + e
      let move := fun i => row i + (if i=u then d else 0) - (if i=v then d else 0)
      cut T<cut T+|d| ∧ good (cut T+|d|) move ∧
        ∀ e, (∃ x, good e x) ↔ cut T+|d|≤e := by
  intro row cut bill T u v hu hv worst d nonzero good move
  have rowTotal : bill row univ=charge W univ := rfl
  have balance x (S : Finset I) : bill x S + bill x Sᶜ=bill x univ := sum_add_sum_compl ..
  have split (S : Finset I) : bill row S=charge W S + cut S := by
    dsimp [bill, row, charge, cut]; rw [← sum_add_distrib]; apply sum_congr rfl
    intro i _; exact (sum_add_sum_compl S (W i)).symm
  have mirror (S : Finset I) : cut Sᶜ=cut S := by
    dsimp [cut]; rw [compl_compl, sum_comm]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; exact sym _ _
  have moved (S : Finset I) : bill move S=bill row S + (if u ∈ S then d else 0)-
      (if v ∈ S then d else 0) := by
    dsimp [bill, move]; rw [sum_sub_distrib, sum_add_distrib]; simp
  have ready : good (cut T+|d|) move := by
    refine ⟨?_, ?_, ?_⟩
    · rw [moved]; simp [rowTotal]
    · rw [moved]; simp [hu, hv]
    · intro S; rw [moved, split]; split_ifs <;>
        linarith only [worst S, le_abs_self d, neg_le_abs d, abs_nonneg d]
  refine ⟨lt_add_of_pos_right _ (abs_pos.mpr nonzero), ready, ?_⟩; intro e; constructor
  · rintro ⟨x, tot, side, ok⟩; have a := ok T; have b := ok Tᶜ
    have rm := split Tᶜ; rw [mirror] at rm; rcases le_or_gt 0 d with pos|neg
    · rw [abs_of_nonneg pos]; linarith only [a, side, split T]
    · rw [abs_of_neg neg]; linarith only [b, rm, side, tot, rowTotal, balance x T, balance row T]
  · intro le; refine ⟨move, ready.1, ready.2.1, ?_⟩; intro S
    linarith only [ready.2.2 S, le]

end MathlibExt.GameTheory.CovarianceCutSubsidy
