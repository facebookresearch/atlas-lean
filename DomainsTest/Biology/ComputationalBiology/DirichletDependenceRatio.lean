/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.DirichletDependenceRatio
import Mathlib.Tactic

/-!
# Tests for the Dirichlet-marginal dependence ratio of alignment columns

The fixture is two columns of five binary sequences with one gap in each column, in different
sequences: the three gap-free sequences carry the residue pairs `(0, 1), (0, 1), (1, 1)`. The
first column then has counts `(2, 1)`, the second `(0, 3)`, and counting without the gap rule
would give `(2, 2)` and `(1, 3)`. With `λ = 3` and `λ' = 1` (so `λ ≠ 2 λ'`), the three marginal
likelihoods are `1/60`, `3/28` and `5/28`, and the dependence ratio is `196/225`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Real ProbabilityTheory
open scoped Nat

namespace DomainsTest.Biology.ComputationalBiology.DirichletDependenceRatio

open Domains.Biology.ComputationalBiology.DirichletDependenceRatio

private theorem gamma_one : Gamma 1 = 1 := Real.Gamma_one

private theorem gamma_two : Gamma 2 = 1 := Real.Gamma_two

private theorem gamma_succ_nat (n : ℕ) (m : ℝ) (hm : m = n + 1) : Gamma m = n ! := by
  rw [hm, Real.Gamma_nat_eq_factorial]

private theorem gamma_three : Gamma 3 = 2 := by
  rw [gamma_succ_nat 2 3 (by norm_num)]; norm_num [Nat.factorial]

private theorem gamma_four : Gamma 4 = 6 := by
  rw [gamma_succ_nat 3 4 (by norm_num)]; norm_num [Nat.factorial]

private theorem gamma_five : Gamma 5 = 24 := by
  rw [gamma_succ_nat 4 5 (by norm_num)]; norm_num [Nat.factorial]

private theorem gamma_six : Gamma 6 = 120 := by
  rw [gamma_succ_nat 5 6 (by norm_num)]; norm_num [Nat.factorial]

private theorem gamma_seven : Gamma 7 = 720 := by
  rw [gamma_succ_nat 6 7 (by norm_num)]; norm_num [Nat.factorial]

private theorem gamma_nine : Gamma 9 = 40320 := by
  rw [gamma_succ_nat 8 9 (by norm_num)]; norm_num [Nat.factorial]

/-- The first column: residues `0, 0, 1`, a gap, then `1`. -/
def colX : Fin 5 → Option (Fin 2) := ![some 0, some 0, some 1, none, some 1]

/-- The second column: residues `1, 1, 1, 0`, then a gap. -/
def colY : Fin 5 → Option (Fin 2) := ![some 1, some 1, some 1, some 0, none]

example : pairCount colX colY (0, 0) = 0 := by decide
example : pairCount colX colY (0, 1) = 2 := by decide
example : pairCount colX colY (1, 0) = 0 := by decide
example : pairCount colX colY (1, 1) = 1 := by decide

example : firstCount colX colY 0 = 2 := by decide
example : firstCount colX colY 1 = 1 := by decide

example : secondCount colX colY 0 = 0 := by decide
example : secondCount colX colY 1 = 3 := by decide

/-- Three of the five sequences have no gap in either column. -/
theorem gapFreeCount_colX_colY : gapFreeCount colX colY = 3 := by decide

/-- The dependence ratio at `λ = 3`, `λ' = 1`:
`(1/60) / ((3/28) (5/28)) = 196/225`, computed from the Gamma-function definition. -/
example : dependenceRatio 3 1 colX colY = 196 / 225 := by
  have h00 : pairCount colX colY (0, 0) = 0 := by decide
  have h01 : pairCount colX colY (0, 1) = 2 := by decide
  have h10 : pairCount colX colY (1, 0) = 0 := by decide
  have h11 : pairCount colX colY (1, 1) = 1 := by decide
  have f0 : firstCount colX colY 0 = 2 := by decide
  have f1 : firstCount colX colY 1 = 1 := by decide
  have s0 : secondCount colX colY 0 = 0 := by decide
  have s1 : secondCount colX colY 1 = 3 := by decide
  simp only [dependenceRatio, dirichletMarginal, Fintype.sum_prod_type, Fintype.prod_prod_type,
    Fin.sum_univ_two, Fin.prod_univ_two, h00, h01, h10, h11, f0, f1, s0, s1]
  norm_num [gamma_one, gamma_two, gamma_three, gamma_four, gamma_five, gamma_six, gamma_seven,
    gamma_nine]

/-- The empirical joint distribution gives the pair `(0, 1)` the mass `2/3`. -/
example : (empiricalJoint colX colY (by rw [gapFreeCount_colX_colY]; norm_num) (0, 1)).toReal =
    2 / 3 := by
  have h01 : pairCount colX colY (0, 1) = 2 := by decide
  simp [empiricalJoint, PMF.ofFintype_apply, h01, gapFreeCount_colX_colY]

/-- The empirical joint distribution gives the pair `(1, 0)` no mass. -/
example : (empiricalJoint colX colY (by rw [gapFreeCount_colX_colY]; norm_num) (1, 0)).toReal =
    0 := by
  have h10 : pairCount colX colY (1, 0) = 0 := by decide
  simp [empiricalJoint, PMF.ofFintype_apply, h10]

/-- Two perfectly correlated columns with a gap in the third sequence: the gap-free pairs are
`(0, 0)` and `(1, 1)`. -/
def colU : Fin 3 → Option (Fin 2) := ![some 0, some 1, none]

/-- The partner column of `colU`. -/
def colV : Fin 3 → Option (Fin 2) := ![some 0, some 1, some 0]

/-- Two gap-free sequences in the correlated pair. -/
theorem gapFreeCount_colU_colV : gapFreeCount colU colV = 2 := by decide

/-- The empirical mutual information of the perfectly correlated pair is `log 2` nats. -/
example : empiricalMI colU colV (by rw [gapFreeCount_colU_colV]; norm_num) = log 2 := by
  have h00 : pairCount colU colV (0, 0) = 1 := by decide
  have h01 : pairCount colU colV (0, 1) = 0 := by decide
  have h10 : pairCount colU colV (1, 0) = 0 := by decide
  have h11 : pairCount colU colV (1, 1) = 1 := by decide
  rw [empiricalMI, InformationTheory.mutualInfo_eq_sum]
  simp only [empiricalJoint, PMF.ofFintype_apply, Fin.sum_univ_two, h00, h01, h10, h11,
    gapFreeCount_colU_colV]
  have h2 : log ((1 / 2 : ℝ) / (1 / 2 * (1 / 2))) = log 2 := by norm_num
  norm_num [ENNReal.toReal_div, h2]
  ring

/-- The dependence ratio of the correlated pair at `λ = 3`, `λ' = 1`: the pair counts
`(1, 0, 0, 1)` give `1/20` (`1/18` with `λ' = 2`), the column counts `(1, 1)` and `(1, 1)` give
`3/14` each, and `R = (1/20) / (3/14)² = 49/45`. -/
example : dependenceRatio 3 1 colU colV = 49 / 45 := by
  have gamma_eight : Gamma 8 = 5040 := by
    rw [gamma_succ_nat 7 8 (by norm_num)]; norm_num [Nat.factorial]
  have h00 : pairCount colU colV (0, 0) = 1 := by decide
  have h01 : pairCount colU colV (0, 1) = 0 := by decide
  have h10 : pairCount colU colV (1, 0) = 0 := by decide
  have h11 : pairCount colU colV (1, 1) = 1 := by decide
  have f0 : firstCount colU colV 0 = 1 := by decide
  have f1 : firstCount colU colV 1 = 1 := by decide
  have s0 : secondCount colU colV 0 = 1 := by decide
  have s1 : secondCount colU colV 1 = 1 := by decide
  simp only [dependenceRatio, dirichletMarginal, Fintype.sum_prod_type, Fintype.prod_prod_type,
    Fin.sum_univ_two, Fin.prod_univ_two, h00, h01, h10, h11, f0, f1, s0, s1]
  norm_num [gamma_one, gamma_two, gamma_three, gamma_four, gamma_six, gamma_eight]

/-- On the gap-free sequences of the first fixture the second column is the constant residue
`1`, so the empirical mutual information is `0`, although the empirical joint distribution
`(2/3, 1/3)` on the pairs `(0, 1)` and `(1, 1)` is not a point mass. -/
example : empiricalMI colX colY (by rw [gapFreeCount_colX_colY]; norm_num) = 0 := by
  have h00 : pairCount colX colY (0, 0) = 0 := by decide
  have h01 : pairCount colX colY (0, 1) = 2 := by decide
  have h10 : pairCount colX colY (1, 0) = 0 := by decide
  have h11 : pairCount colX colY (1, 1) = 1 := by decide
  rw [empiricalMI, InformationTheory.mutualInfo_eq_sum]
  simp only [empiricalJoint, PMF.ofFintype_apply, Fin.sum_univ_two, h00, h01, h10, h11,
    gapFreeCount_colX_colY]
  norm_num [ENNReal.toReal_div]

/-- The Gamma-function formula of the dependence ratio, with `|A|² = 4` pair cells. -/
example : dependenceRatio 3 1 colX colY =
    (Gamma (2 ^ 2 * 1) / Gamma (3 + 2 ^ 2 * 1) *
        ∏ p, Gamma (pairCount colX colY p + 1) / Gamma 1) /
      ((Gamma (2 * 3) / Gamma (3 + 2 * 3) * ∏ a, Gamma (firstCount colX colY a + 3) / Gamma 3) *
        (Gamma (2 * 3) / Gamma (3 + 2 * 3) *
          ∏ b, Gamma (secondCount colX colY b + 3) / Gamma 3)) := by
  rw [dependenceRatio_eq, gapFreeCount_colX_colY]
  norm_num

/-- With two residues, `λ = 2` and `λ' = 1` satisfy `λ = 2 λ'`, so summing the pair model over the
second column gives the single-column model with `λ = 2` for every sample. -/
example : (∀ (N : ℕ) (s : Fin N → Fin 2),
      ∑ t : Fin N → Fin 2, dirichletMarginal (fun _ : Fin 2 × Fin 2 => (1 : ℝ))
        (fun p => #{k | (s k, t k) = p}) =
      dirichletMarginal (fun _ : Fin 2 => (2 : ℝ)) (fun a => #{k | s k = a})) := by
  have h := (sum_dirichletMarginal_pair_eq_iff (A := Fin 2) (by simp) (lam := 2) (lam' := 1)
    (by norm_num) (by norm_num)).2 (by simp)
  exact h

/-- The log dependence ratio is `n I + O(log n)` for binary alignments. -/
example : ∃ K, ∀ (N : ℕ) (x y : Fin N → Option (Fin 2)) (h : 2 ≤ gapFreeCount x y),
    |log (dependenceRatio 3 1 x y) - gapFreeCount x y * empiricalMI x y (by omega)| ≤
      K * log (gapFreeCount x y) :=
  exists_abs_log_dependenceRatio_sub_le (by norm_num) (by norm_num)

end DomainsTest.Biology.ComputationalBiology.DirichletDependenceRatio
