/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Komlos.Main
public import MathlibExt.Combinatorics.MatrixDiscrepancy

/-!
# The Komlós constant is at most 36

The Komlós bound `Komlos.discrepancy_le_of_forall_sum_sq_le_one` of Karingula and Lovett gives,
for every real matrix whose columns have Euclidean norm at most `1`, a `±1` colouring of the
columns whose signed sum has every coordinate at most `36` in absolute value. In the terms of
`MathlibExt.Combinatorics.MatrixDiscrepancy`, every column-admissible square matrix has
discrepancy at most `36`, so the Komlós constant is at most `36`; in particular it is finite, and
the uniform rectangular bound holds.

## References

* S. R. Karingula and S. Lovett, *An elementary proof of the Komlós conjecture*,
  arXiv:2609.20979v2 (2026), Theorem 1.2.
-/

@[expose] public section

namespace MatrixDiscrepancy

/-- **Komlós bound for a column-admissible matrix.** Every real $m \times n$ matrix whose columns
have Euclidean norm at most $1$ has discrepancy at most $36$. -/
theorem discrepancy_le_thirtySix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ColumnAdmissible A) : discrepancy A ≤ 36 := by
  classical
  obtain ⟨χ, hχ, hbd⟩ := Komlos.discrepancy_le_iff.1
    (Komlos.discrepancy_le_of_forall_sum_sq_le_one A hA)
  refine (discrepancy_le_iff A 36).2 ⟨fun j => if χ j = 1 then 1 else 0, ?_⟩
  have hsign : (fun j => signValue (if χ j = 1 then 1 else 0)) = χ := by
    funext j
    rcases hχ j with h | h
    · simp [signValue, h]
    · simp only [signValue, h]
      norm_num
  rw [hsign]
  have h36 : (36 : ENNReal) = ENNReal.ofReal 36 := by norm_num
  rw [h36]
  exact ENNReal.ofReal_le_ofReal hbd

/-- **The Komlós constant is at most $36$.** For every $n \ge 1$, every real $n \times n$ matrix
whose columns have Euclidean norm at most $1$ has discrepancy at most $36$. -/
theorem komlosConstant_le_thirtySix : komlosConstant ≤ 36 :=
  (komlosConstant_le_iff 36).2 fun n _ =>
    (dimensionConstant_le_iff n 36).2 fun _ hA => discrepancy_le_thirtySix hA

/-- **The Komlós constant is finite.** -/
theorem komlosConstant_lt_top : komlosConstant < ⊤ :=
  komlosConstant_le_thirtySix.trans_lt (by norm_num)

/-- **The uniform rectangular Komlós bound holds.** There is a real constant $C > 0$ such that
for all natural numbers $n$ and $d$ and all vectors $v_1, \dots, v_n \in \mathbb{R}^d$ of
Euclidean norm at most $1$ there are signs $\varepsilon_1, \dots, \varepsilon_n \in \{-1, 1\}$
with $\left|\sum_{i=1}^{n} \varepsilon_i v_{ij}\right| \le C$ for every coordinate index $j$. -/
theorem uniformRectangularBound : UniformRectangularBound :=
  KomlosDiscrepancyWanted.constantFormulationEquivalence_holds.2 komlosConstant_lt_top

end MatrixDiscrepancy
