/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.MarcusTardos
import Mathlib.Order.Monotone.Defs

/-!
# Marcus–Tardos theorem tests

Concrete instances of the Marcus–Tardos linear bound: a containing `2 × 2`
all-ones matrix, a single-one `3 × 3` matrix avoiding the `2 × 2` identity pattern
with its linear bound, a two-one `2 × 2` anti-diagonal matrix avoiding the identity
only through column order with its linear bound, a two-one `2 × 2` identity matrix
avoiding the `2 × 2` reversal with its linear bound, the `2 × 2` all-zero avoidance
bound, and the empty pattern contained in the 2 × 2 all-ones matrix.
-/

namespace MathlibExtTest.ComputerScience.MarcusTardos

def testAllOnes : Matrix (Fin 2) (Fin 2) Bool := fun _ _ => true

def testIdPi : Equiv.Perm (Fin 2) := Equiv.refl _

example : MetaMathlibExt.ContainsPermutationMatrix testAllOnes testIdPi := by
  refine ⟨fun i => i, fun i => i, strictMono_id, fun i => rfl, ?_⟩
  have h1 : (List.ofFn fun i : Fin 2 => ((i : Fin 2).val : ℕ)) = [0, 1] := rfl
  have h2 : (List.ofFn fun i : Fin 2 => ((testIdPi i).val : ℕ)) = [0, 1] := rfl
  rw [h1, h2]
  exact of_decide_eq_true rfl

def testSingle : Matrix (Fin 3) (Fin 3) Bool :=
  fun i j => decide (i.val = 0 ∧ j.val = 0)

example : MetaMathlibExt.binaryMatrixOneCount testSingle = 1 := by decide

example : ¬ MetaMathlibExt.ContainsPermutationMatrix testSingle testIdPi := by
  intro h
  obtain ⟨r, c, hr, hone, -⟩ := h
  have h01 : (0 : Fin 2) < 1 := by decide
  have hr01 : r 0 < r 1 := hr h01
  have hne : r 0 ≠ r 1 := ne_of_lt hr01
  have h0 := hone 0
  have h1 := hone 1
  simp only [testSingle] at h0 h1
  have e0 := of_decide_eq_true h0
  have e1 := of_decide_eq_true h1
  have r0eq : r 0 = 0 := Fin.ext e0.1
  have r1eq : r 1 = 0 := Fin.ext e1.1
  exact hne (r0eq.trans r1eq.symm)

example : ∃ C : ℕ, 0 < C ∧ MetaMathlibExt.binaryMatrixOneCount testSingle ≤ C * 3 := by
  obtain ⟨C, hCpos, hCbound⟩ :=
    MetaMathlibExt.exists_linear_bound_of_avoidsPermutationMatrix 2 testIdPi
  have hAv : ¬ MetaMathlibExt.ContainsPermutationMatrix testSingle testIdPi := by
    intro h
    obtain ⟨r, c, hr, hone, -⟩ := h
    have h01 : (0 : Fin 2) < 1 := by decide
    have hr01 : r 0 < r 1 := hr h01
    have hne : r 0 ≠ r 1 := ne_of_lt hr01
    have h0 := hone 0
    have h1 := hone 1
    simp only [testSingle] at h0 h1
    have e0 := of_decide_eq_true h0
    have e1 := of_decide_eq_true h1
    have r0eq : r 0 = 0 := Fin.ext e0.1
    have r1eq : r 1 = 0 := Fin.ext e1.1
    exact hne (r0eq.trans r1eq.symm)
  exact ⟨C, hCpos, hCbound 3 testSingle hAv⟩

def testAntiDiag : Matrix (Fin 2) (Fin 2) Bool :=
  fun i j => decide (i.val + j.val = 1)

example : MetaMathlibExt.binaryMatrixOneCount testAntiDiag = 2 := by decide

theorem testAntiDiag_avoids :
    ¬ MetaMathlibExt.ContainsPermutationMatrix testAntiDiag testIdPi := by
  intro h
  obtain ⟨r, c, hr, hone, hpat⟩ := h
  have h01 : (0 : Fin 2) < 1 := by decide
  have hr01 : r 0 < r 1 := hr h01
  have hrv : (r 0).val < (r 1).val := hr01
  have h0 := hone 0
  have h1 := hone 1
  simp only [testAntiDiag] at h0 h1
  have e0 := of_decide_eq_true h0
  have e1 := of_decide_eq_true h1
  have hr0lt := (r 0).isLt
  have hr1lt := (r 1).isLt
  have hc0 : (c 0).val = 1 := by omega
  have hc1 : (c 1).val = 0 := by omega
  have hclist : (List.ofFn fun i : Fin 2 => ((c i).val : ℕ)) = [(c 0).val, (c 1).val] :=
    rfl
  have hplist : (List.ofFn fun i : Fin 2 => ((testIdPi i).val : ℕ)) = [0, 1] := rfl
  rw [hclist, hc0, hc1, hplist] at hpat
  revert hpat
  decide

example : MetaMathlibExt.binaryMatrixOneCount testAntiDiag ≤
    Classical.choose
      (MetaMathlibExt.exists_linear_bound_of_avoidsPermutationMatrix 2 testIdPi) * 2 := by
  have hspec := Classical.choose_spec
    (MetaMathlibExt.exists_linear_bound_of_avoidsPermutationMatrix 2 testIdPi)
  obtain ⟨-, hbound⟩ := hspec
  exact hbound 2 testAntiDiag testAntiDiag_avoids

def testId : Matrix (Fin 2) (Fin 2) Bool :=
  fun i j => decide (i.val = j.val)

def testSwapPi : Equiv.Perm (Fin 2) := Equiv.swap 0 1

example : MetaMathlibExt.binaryMatrixOneCount testId = 2 := by decide

theorem testId_avoids_swap :
    ¬ MetaMathlibExt.ContainsPermutationMatrix testId testSwapPi := by
  intro h
  obtain ⟨r, c, hr, hone, hpat⟩ := h
  have h01 : (0 : Fin 2) < 1 := by decide
  have hr01 : r 0 < r 1 := hr h01
  have hrv : (r 0).val < (r 1).val := hr01
  have h0 := hone 0
  have h1 := hone 1
  simp only [testId] at h0 h1
  have e0 := of_decide_eq_true h0
  have e1 := of_decide_eq_true h1
  have hr0lt := (r 0).isLt
  have hr1lt := (r 1).isLt
  have hr0v : (r 0).val = 0 := by omega
  have hr1v : (r 1).val = 1 := by omega
  have hc0 : (c 0).val = 0 := by omega
  have hc1 : (c 1).val = 1 := by omega
  have hclist : (List.ofFn fun i : Fin 2 => ((c i).val : ℕ)) = [(c 0).val, (c 1).val] :=
    rfl
  have hplist : (List.ofFn fun i : Fin 2 => ((testSwapPi i).val : ℕ)) = [1, 0] := rfl
  rw [hclist, hc0, hc1, hplist] at hpat
  revert hpat
  decide

example : MetaMathlibExt.binaryMatrixOneCount testId ≤
    Classical.choose
      (MetaMathlibExt.exists_linear_bound_of_avoidsPermutationMatrix 2 testSwapPi) * 2 := by
  have hspec := Classical.choose_spec
    (MetaMathlibExt.exists_linear_bound_of_avoidsPermutationMatrix 2 testSwapPi)
  obtain ⟨-, hbound⟩ := hspec
  exact hbound 2 testId testId_avoids_swap

def testZero : Matrix (Fin 2) (Fin 2) Bool := fun _ _ => false

def testOnePi : Equiv.Perm (Fin 1) := Equiv.refl _

example : MetaMathlibExt.binaryMatrixOneCount testZero = 0 := by decide

example : ¬ MetaMathlibExt.ContainsPermutationMatrix testZero testOnePi := by
  intro h
  obtain ⟨r, c, -, hone, -⟩ := h
  have h0 := hone 0
  simp [testZero] at h0

example : ∃ C : ℕ, 0 < C ∧ MetaMathlibExt.binaryMatrixOneCount testZero ≤ C * 2 := by
  obtain ⟨C, hCpos, hCbound⟩ :=
    MetaMathlibExt.exists_linear_bound_of_avoidsPermutationMatrix 1 testOnePi
  have hAv : ¬ MetaMathlibExt.ContainsPermutationMatrix testZero testOnePi := by
    intro h
    obtain ⟨r, c, -, hone, -⟩ := h
    have h0 := hone 0
    simp [testZero] at h0
  exact ⟨C, hCpos, hCbound 2 testZero hAv⟩

def testEmptyPi : Equiv.Perm (Fin 0) := Equiv.refl _

example : MetaMathlibExt.ContainsPermutationMatrix testAllOnes testEmptyPi := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun a b _ => a.elim0, fun i => i.elim0, ?_⟩
  have h1 : (List.ofFn fun i : Fin 0 => ((i.elim0 : Fin 2).val : ℕ)) = [] := rfl
  have h2 : (List.ofFn fun i : Fin 0 => ((testEmptyPi i).val : ℕ)) = [] := rfl
  rw [h1, h2]
  exact of_decide_eq_true rfl

end MathlibExtTest.ComputerScience.MarcusTardos
