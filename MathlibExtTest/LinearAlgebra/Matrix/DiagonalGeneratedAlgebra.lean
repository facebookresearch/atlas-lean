/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.DiagonalGeneratedAlgebra
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open Matrix Relation

namespace GeneratorTests
variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
private abbrev Generated (d : ι → K) (B : Matrix ι ι K) :=
  Algebra.adjoin K ({diagonal d, B} : Set (Matrix ι ι K))
private abbrev Reach (B : Matrix ι ι K) (j i : ι) := ReflTransGen (fun u v => B v u ≠ 0) j i

namespace Diamond

private def d (i : Fin 4) : ℚ := i.val

private lemma hd : Function.Injective d := fun _ _ h => Fin.ext (Nat.cast_inj.mp h)

/-- Columns are sources. The routes `0 → 1 → 3` and `0 → 2 → 3` have opposite weights. -/
private def B : Matrix (Fin 4) (Fin 4) ℚ
  | 1, 0 | 2, 0 | 3, 1 => 1
  | 3, 2 => -1
  | _, _ => 0

private lemma fromSink {v : Fin 4} (p : Reach B 3 v) : v = 3 := by
  have sink : ∀ i : Fin 4, B i 3 = 0 := by decide
  induction p with
  | refl => rfl
  | tail _ edge ih => exact (edge (ih ▸ sink _)).elim

/-- Although the direct entry vanishes and the two-step contributions cancel, the
forward matrix unit belongs to the algebra; the reverse matrix unit does not. -/
example :
    B 3 0 = 0 ∧ (B ^ 2) 3 0 = 0 ∧
      single 3 0 (1 : ℚ) ∈ Generated d B ∧ single 0 3 (1 : ℚ) ∉ Generated d B := by
  have criterion := Matrix.mem_adjoin_diagonal_pair_iff_reachable d hd B
  refine ⟨rfl, ?_, (criterion _).2 ?_, ?_⟩
  · rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four]
    change (0 * 0 + 1 * 1 + (-1) * 1 + 0 * 0 : ℚ) = 0
    norm_num
  · intro i j h
    have hi : i = 3 := by by_contra hn; simp [Matrix.single, Ne.symm hn] at h
    have hj : j = 0 := by by_contra hn; simp [Matrix.single, Ne.symm hn] at h
    subst i j
    have path : Reach B 0 1 := .single (by decide)
    exact path.tail (by decide)
  · intro h
    exact (by decide : (0 : Fin 4) ≠ 3) (fromSink ((criterion _).1 h 0 3 (by decide)))

end Diamond
end GeneratorTests

namespace SwapTest

open Matrix
private abbrev F := ZMod 2
private abbrev M := Matrix (Fin 2) (Fin 2) F
private def swap : M := !![0, 1; 1, 0]

private lemma connected : MetaMathlibExt.Matrix.IsSupportIrreducible swap := by
  apply MetaMathlibExt.Matrix.IsSupportIrreducible.of_forall_ne_zero
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [swap, Matrix.of_apply] at *

-- A strongly connected support does give the full algebra for distinct diagonal entries.
private def distinct (i : Fin 2) : ZMod 2 := i.val

example : Algebra.adjoin F ({diagonal distinct, swap} : Set M) = ⊤ := by
  apply (Matrix.adjoin_diagonal_pair_eq_top_iff _ _ _).mpr connected
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [distinct] at *

-- The same support does not suffice for a scalar diagonal generator: the whole algebra
-- commutes with the swap, but E₀₀ does not.
example : Algebra.adjoin F ({0, swap} : Set M) ≠ ⊤ := by
  intro h
  have hc : Algebra.adjoin F ({0, swap} : Set M) ≤ Subalgebra.centralizer F ({swap} : Set M) := by
    apply Algebra.adjoin_le
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact zero_mem _
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact (Subalgebra.mem_centralizer_iff F).mpr (by simp)
  have hh : single (0 : Fin 2) (0 : Fin 2) (1 : F) ∈ Subalgebra.centralizer F ({swap} : Set M) :=
    hc (h ▸ Algebra.mem_top)
  have comm := (Subalgebra.mem_centralizer_iff F).mp hh swap (Set.mem_singleton swap)
  have hij := congrArg (fun C : M => C 1 0) comm
  norm_num [swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] at hij

end SwapTest
