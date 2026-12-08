/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.QuantumInformation.StabilizerCodeStandardForm

/-!
# Tests for stabilizer-code standard form

The constrained blocks imply independence of the new generators. A three-qubit,
two-generator corollary exercises both row blocks and all three column blocks.
-/

namespace CSLibExtTest.QuantumInformation.StabilizerCodeStandardForm

open Cslib.CodingTheory Cslib.StabilizerGroupWanted
open CSLibExt.QuantumInformation.StabilizerCodeStandardForm
open scoped BigOperators

private theorem independent_of_blocks {n k r : ℕ} (N : Fin (n - k) → PauliGroup n)
    (σ : Equiv.Perm (Fin n))
    (hx : ∀ j i, j.val < r → i.val < r →
      (N j).x (σ i) = if j.val = i.val then 1 else 0)
    (hx0 : ∀ j i, r ≤ j.val → (N j).x (σ i) = 0)
    (hz : ∀ j i, r ≤ j.val → r ≤ i.val → i.val < n - k →
      (N j).z (σ i) = if j.val - r = i.val - r then 1 else 0) :
    LinearIndependent (ZMod 2) fun j => (N j).vec := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hcx : ∀ i : Fin n, ∑ l, c l * (N l).x (σ i) = 0 := by
    intro i
    have h := congrArg (fun v : (Fin n → ZMod 2) × (Fin n → ZMod 2) => v.1 (σ i)) hc
    simpa only [PauliGroup.vec, Prod.fst, Prod.snd, Prod.fst_sum,
      Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_zero,
      Pi.zero_apply] using h
  have hcz : ∀ i : Fin n, ∑ l, c l * (N l).z (σ i) = 0 := by
    intro i
    have h := congrArg (fun v : (Fin n → ZMod 2) × (Fin n → ZMod 2) => v.2 (σ i)) hc
    simpa only [PauliGroup.vec, Prod.fst, Prod.snd, Prod.snd_sum,
      Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_zero,
      Pi.zero_apply] using h
  have hupper : ∀ l, l.val < r → c l = 0 := by
    intro l hl
    let i : Fin n := ⟨l.val, lt_of_lt_of_le l.isLt (Nat.sub_le n k)⟩
    have hcol : ∀ q, (N q).x (σ i) = if q = l then 1 else 0 := by
      intro q
      by_cases hq : q.val < r
      · simpa only [i, Fin.ext_iff] using hx q i hq hl
      · rw [hx0 q i (Nat.le_of_not_lt hq)]
        have hne : q ≠ l := by intro h; subst q; exact hq hl
        simp [hne]
    simpa only [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using hcx i
  by_cases hj : j.val < r
  · exact hupper j hj
  · let i : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le n k)⟩
    have hcol : ∀ q, c q * (N q).z (σ i) = if q = j then c j else 0 := by
      intro q
      by_cases hq : q.val < r
      · rw [hupper q hq, zero_mul]
        have hne : q ≠ j := by intro h; subst q; exact hj hq
        simp [hne]
      · rw [hz q i (Nat.le_of_not_lt hq) (Nat.le_of_not_lt hj) j.isLt]
        have heq : q.val - r = i.val - r ↔ q = j := by
          change q.val - r = j.val - r ↔ q = j
          rw [Fin.ext_iff]
          omega
        simp only [heq]
        by_cases h : q = j <;> simp [h]
    simpa only [hcol, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hcz i

private theorem three_qubits (S : Subgroup (PauliGroup 3)) (hS : IsStabilizerGroup S)
    (M : Fin 2 → PauliGroup 3) (hmem : ∀ j, M j ∈ S)
    (hind : LinearIndependent (ZMod 2) fun j => (M j).vec)
    (hgen : S = Subgroup.closure (Set.range M))
    (hr : 1 = Matrix.rank (fun j i => (M j).x i)) :
    ∃ N : Fin 2 → PauliGroup 3, (∀ j, N j ∈ S) ∧
      S = Subgroup.closure (Set.range N) ∧ ∃ σ : Equiv.Perm (Fin 3),
        LinearIndependent (ZMod 2) (fun j => (N j).vec) ∧
        (N 0).x (σ 0) = 1 ∧
        (N 1).x (σ 0) = 0 ∧ (N 1).x (σ 1) = 0 ∧ (N 1).x (σ 2) = 0 ∧
        (N 1).z (σ 1) = 1 := by
  obtain ⟨N, hNmem, hNgen, σ, _, _, _, _, _, _, _,
    hx, _, _, _, _, _, hx0, _, hzI, _⟩ :=
    stabilizerCode_standardForm (n := 3) (k := 1) (by decide) S hS M hmem hind hgen 1 hr
  refine ⟨N, hNmem, hNgen, σ, independent_of_blocks N σ hx hx0 hzI, ?_,
    hx0 1 0 (by decide), hx0 1 1 (by decide), hx0 1 2 (by decide), ?_⟩
  · exact hx 0 0 (by decide) (by decide)
  · exact hzI 1 1 (by decide) (by decide) (by decide)

end CSLibExtTest.QuantumInformation.StabilizerCodeStandardForm
