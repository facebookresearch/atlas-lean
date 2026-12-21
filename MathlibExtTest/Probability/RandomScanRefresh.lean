/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomScanRefresh
import Mathlib.Tactic

/-! # Random scan on a bit and a trit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.3.2.2, Lemma 4.33, p. 107, concerns simultaneous tensor
moves. These asynchronous examples distinguish the two component rates and the mixed sector. -/

open Matrix Finset MathlibExt.Probability.RandomScan MathlibExt.Combinatorics.SpectralExpander

private abbrev A (i : Bool) := Fin (if i then 3 else 2)
private instance instNontrivialA (i : Bool) : Nontrivial (A i) := by
  cases i
  · exact (inferInstance : Nontrivial (Fin 2))
  · exact (inferInstance : Nontrivial (Fin 3))
private noncomputable def p (i : Bool) : ℝ := if i then 3 / 4 else 1 / 4
private lemma total : ∑ i, p i = 1 := by norm_num [p]
private lemma pos i : 0 ≤ p i := by cases i <;> norm_num [p]
private def z (i : Bool) : A i := ⟨0, by cases i <;> decide⟩
private def u (i : Bool) : A i := ⟨1, by cases i <;> decide⟩

-- Exactly one coordinate can change. Redrawing the current value gives a positive loop.
example : kernel A p z z = 3 / 8 ∧ kernel A p z u = 0 := by
  norm_num [kernel, refresh, Matrix.sum_apply, p, A, z, u]

example : kernel A p * sector A {false} = (3 / 4 : ℝ) • sector A {false} ∧
    kernel A p * sector A {true} = (1 / 4 : ℝ) • sector A {true} ∧
    kernel A p * sector A univ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [action A p total] <;> norm_num [p]

example : IsLeast {l : ℝ | 0 ≤ l ∧ IsSpectralBound (kernel A p) l} (3 / 4) := by
  have h := optimal A p total pos false (by intro i; cases i <;> norm_num [p])
  norm_num [p] at h; exact h

example : (kernel A p ^ 2).trace = 27 / 16 := by
  rw [return_trace A p total]
  have all : (univ : Finset (Finset Bool)) = {∅, {false}, {true}, univ} := by decide +kernel
  rw [all]; simp (disch := decide) only [sum_insert, sum_singleton]
  norm_num [p, A, Bool.univ_eq]

example : let q (i : Bool) : ℝ := if i then 1 else 0
    IsLeast {l : ℝ | 0 ≤ l ∧ IsSpectralBound (kernel A q) l} 1 := by
  intro q; have h := optimal A q (by simp [q]) (by intro i; cases i <;> simp [q]) false
    (by intro i; cases i <;> simp [q])
  simpa [q] using h
