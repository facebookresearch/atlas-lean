/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.KFoldThreshold
public import CSLibExtTest.Computability.Complexity.QMA.AcceptanceOperatorTests

/-!
# Tests: k-fold threshold identity
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
namespace CslibTest.Complexity.Classes.QMA

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA

#print axioms applyCircuit_kfoldFanoutGates_append_kfoldCopyGates_blockProd
#print axioms acceptProb_applyCircuit_kfoldGates
#print axioms acceptProb_applyCircuit_kfoldGates_one

/-- At real threshold `2`, the only outcome pattern on `Fin 2` reaching the threshold is the
all-`true` pattern. -/
private theorem filter_two_eq_singleton :
    Finset.univ.filter (fun b : Fin 2 → Bool => (2 : ℝ) ≤ acceptCount b) =
      {(fun _ => true)} := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    acceptCount, Fin.sum_univ_two]
  constructor
  · intro h
    cases hb0 : b 0 <;> cases hb1 : b 1
    · norm_num [hb0, hb1] at h
    · norm_num [hb0, hb1] at h
    · norm_num [hb0, hb1] at h
    · funext i
      exact (Fin.forall_fin_two (p := fun i => b i = true)).mpr ⟨hb0, hb1⟩ i
  · intro h
    subst h
    norm_num

/-- At real threshold `3`, no outcome pattern on `Fin 2` reaches the threshold. -/
private theorem filter_three_eq_empty :
    Finset.univ.filter (fun b : Fin 2 → Bool => (3 : ℝ) ≤ acceptCount b) = ∅ := by
  ext b
  constructor
  · intro hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, acceptCount,
      Fin.sum_univ_two] at hb
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> norm_num [hb0, hb1] at hb
  · intro hb
    simp at hb

/-- Block digits determine the index: equal digits at every block give equal indices. -/
private theorem blockDigit_inj_of_forall {k m : ℕ} {s t : Fin (2 ^ (k * m))}
    (h : ∀ i : Fin k, blockDigit k m i s = blockDigit k m i t) : s = t := by
  have hsym : (blockEquiv k m).symm s = (blockEquiv k m).symm t := by
    funext i
    simp only [blockEquiv_symm_apply]
    exact h i
  have hcon := congrArg ⇑(blockEquiv k m) hsym
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hcon

/-- A block operator with every block the identity matrix is the identity matrix. -/
private theorem blockOp_one {k m : ℕ} :
    blockOp (fun _ : Fin k => (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) = 1 := by
  ext s t
  simp only [blockOp, Matrix.one_apply]
  by_cases h : s = t
  · subst h
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin k, blockDigit k m i s ≠ blockDigit k m i t := by
      by_contra hc
      apply h
      apply blockDigit_inj_of_forall
      intro i
      by_contra hi
      exact hc ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- A threshold block over the zero operator vanishes when some block accepts. -/
private theorem thresholdBlockOp_zero_of_exists_true {k m : ℕ} {b : Fin k → Bool}
    (i : Fin k) (hi : b i = true) :
    thresholdBlockOp (0 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) b = 0 := by
  ext s t
  simp only [thresholdBlockOp, blockOp, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- A threshold block over the identity operator at the all-`true` pattern is the identity. -/
private theorem thresholdBlockOp_allTrue_one {k m : ℕ} :
    thresholdBlockOp (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
        (fun _ : Fin k => true) = 1 := by
  simp only [thresholdBlockOp]
  exact blockOp_one

/-- Two copies of the empty verifier on input `[true]`, witness width `1`, no ancillas, at
threshold `2`: every witness vector on `2 * 1` qubits is accepted with its squared norm. -/
theorem k2_1_true_threshold_two (Ψ : Fin (2 ^ (2 * 1)) → ℂ) :
    acceptProb (applyCircuit ([true].length + 2 * 1 + kfoldAncilla 2 [true].length 0)
        (kfoldGates 2 2 [true].length 1 0 [])
        (tensorProd (tensorProd (basisState [true]) Ψ)
          (zeroState (kfoldAncilla 2 [true].length 0)))) =
      sqNorm Ψ := by
  have hgs : ∀ g ∈ ([] : List QGate), QGateWellFormed ([true].length + 1 + 0) g := by
    simp
  have hN : 0 < [true].length + 1 + 0 := by decide
  rw [acceptProb_applyCircuit_kfoldGates hgs hN Ψ]
  simp only [Nat.cast_ofNat]
  have hQ : acceptOp [true] 1 0 [] = 1 := by
    have h := acceptOp_cons_nil true [] 1 0
    simpa using h
  rw [hQ]
  have hT : thresholdOp 2 (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) 2 = 1 := by
    unfold thresholdOp
    rw [filter_two_eq_singleton, Finset.sum_singleton]
    exact thresholdBlockOp_allTrue_one
  rw [hT, Matrix.one_mulVec]
  exact (sqNorm_eq_re_star_dotProduct Ψ).symm

#print axioms k2_1_true_threshold_two

/-- Two copies of the empty verifier on input `[true]`, witness width `1`, no ancillas, at
threshold `3`: every witness vector on `2 * 1` qubits has acceptance `0`, since no outcome
pattern reaches the threshold. -/
theorem k2_1_true_threshold_three (Ψ : Fin (2 ^ (2 * 1)) → ℂ) :
    acceptProb (applyCircuit ([true].length + 2 * 1 + kfoldAncilla 2 [true].length 0)
        (kfoldGates 2 3 [true].length 1 0 [])
        (tensorProd (tensorProd (basisState [true]) Ψ)
          (zeroState (kfoldAncilla 2 [true].length 0)))) =
      0 := by
  have hgs : ∀ g ∈ ([] : List QGate), QGateWellFormed ([true].length + 1 + 0) g := by
    simp
  have hN : 0 < [true].length + 1 + 0 := by decide
  rw [acceptProb_applyCircuit_kfoldGates hgs hN Ψ]
  simp only [Nat.cast_ofNat]
  have hQ : acceptOp [true] 1 0 [] = 1 := by
    have h := acceptOp_cons_nil true [] 1 0
    simpa using h
  rw [hQ]
  have hT : thresholdOp 2 (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) 3 = 0 := by
    unfold thresholdOp
    rw [filter_three_eq_empty, Finset.sum_empty]
  rw [hT, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]

#print axioms k2_1_true_threshold_three

/-- Two copies of the empty verifier on input `[false]`, witness width `1`, no ancillas, at
threshold `1`: every witness vector on `2 * 1` qubits has acceptance `0`. -/
theorem k2_1_false_threshold_one (Ψ : Fin (2 ^ (2 * 1)) → ℂ) :
    acceptProb (applyCircuit ([false].length + 2 * 1 + kfoldAncilla 2 [false].length 0)
        (kfoldGates 2 1 [false].length 1 0 [])
        (tensorProd (tensorProd (basisState [false]) Ψ)
          (zeroState (kfoldAncilla 2 [false].length 0)))) =
      0 := by
  have hgs : ∀ g ∈ ([] : List QGate), QGateWellFormed ([false].length + 1 + 0) g := by
    simp
  have hN : 0 < [false].length + 1 + 0 := by decide
  rw [acceptProb_applyCircuit_kfoldGates hgs hN Ψ]
  simp only [Nat.cast_one]
  have hQ : acceptOp [false] 1 0 [] = 0 := by
    have h := acceptOp_cons_nil false [] 1 0
    simpa using h
  rw [hQ]
  have hmem : ∀ b ∈ Finset.univ.filter
      (fun b : Fin 2 → Bool => (1 : ℝ) ≤ acceptCount b), ∃ i : Fin 2, b i = true := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, acceptCount,
      Fin.sum_univ_two] at hb
    cases hb0 : b 0 <;> cases hb1 : b 1
    · norm_num [hb0, hb1] at hb
    · exact ⟨1, hb1⟩
    · exact ⟨0, hb0⟩
    · exact ⟨0, hb0⟩
  have hT : thresholdOp 2 (0 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) 1 = 0 := by
    unfold thresholdOp
    apply Finset.sum_eq_zero
    intro b hb
    obtain ⟨i, hi⟩ := hmem b hb
    exact thresholdBlockOp_zero_of_exists_true i hi
  rw [hT, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]

#print axioms k2_1_false_threshold_one

/-- At `2` copies, input width `1`, witness width `1`, no ancillas, rest position `0` is `0`
(the input branch). -/
theorem k2_restPos_zero_eq_zero : (kfoldRestPos 2 1 1 0) 0 = 0 := by
  decide

#print axioms k2_restPos_zero_eq_zero

/-- At `2` copies, input width `1`, witness width `1`, no ancillas, rest position `1` is the
work base `kfoldWorkBase 2 1 1 0`; both sides compute to `5`, the first counter work cell. -/
theorem k2_restPos_one_eq_workBase : (kfoldRestPos 2 1 1 0) 1 = kfoldWorkBase 2 1 1 0 := by
  decide

#print axioms k2_restPos_one_eq_workBase

/-- At `2` copies, input width `1`, witness width `1`, no ancillas, rest position `4` is the
counter target `kfoldTarget 2 1 1 0`; both sides compute to `8`. -/
theorem k2_restPos_four_eq_target : (kfoldRestPos 2 1 1 0) 4 = kfoldTarget 2 1 1 0 := by
  decide

#print axioms k2_restPos_four_eq_target

/-- The one-qubit accepting projector kills the `|0⟩` diagonal entry. -/
private theorem proj_one_zero_zero : acceptProjector 1 0 0 = 0 := by
  have hq : qBit 0 0 ≠ 1 := by decide
  simp [acceptProjector, hq]

/-- The one-qubit accepting projector keeps the `|1⟩` diagonal entry. -/
private theorem proj_one_one_one : acceptProjector 1 1 1 = 1 := by
  have hq : qBit 0 1 = 1 := by decide
  simp [acceptProjector, hq]

/-- The one-qubit accepting projector has no `(0, 1)` entry. -/
private theorem proj_one_zero_one : acceptProjector 1 0 1 = 0 := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simp [acceptProjector, hne]

/-- The one-qubit accepting projector has no `(1, 0)` entry. -/
private theorem proj_one_one_zero : acceptProjector 1 1 0 = 0 := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp [acceptProjector, hne]

/-- The all-`true` threshold block over the one-qubit accepting projector is the block
operator with every block that projector. -/
private theorem thresholdBlockOp_allTrue_proj :
    thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) =
      blockOp (fun _ : Fin 2 => acceptProjector 1) := by
  simp only [thresholdBlockOp, ite_true]

/-- All-`true` block entry at `(0, 0)`: both digits are `0`, so the product vanishes. -/
private theorem tb_allTrue_zero_zero :
    thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) 0 0 = 0 := by
  rw [thresholdBlockOp_allTrue_proj]
  simp only [blockOp, Fin.prod_univ_two]
  rw [show blockDigit 2 1 0 (0 : Fin (2 ^ (2 * 1))) = 0 from by decide,
    show blockDigit 2 1 1 (0 : Fin (2 ^ (2 * 1))) = 0 from by decide,
    proj_one_zero_zero]
  simp

/-- All-`true` block entry at `(0, 3)`: the low digits differ, so the product vanishes. -/
private theorem tb_allTrue_zero_three :
    thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) 0 3 = 0 := by
  rw [thresholdBlockOp_allTrue_proj]
  simp only [blockOp, Fin.prod_univ_two]
  rw [show blockDigit 2 1 0 (0 : Fin (2 ^ (2 * 1))) = 0 from by decide,
    show blockDigit 2 1 0 (3 : Fin (2 ^ (2 * 1))) = 1 from by decide,
    show blockDigit 2 1 1 (0 : Fin (2 ^ (2 * 1))) = 0 from by decide,
    show blockDigit 2 1 1 (3 : Fin (2 ^ (2 * 1))) = 1 from by decide,
    proj_one_zero_one]
  simp

/-- All-`true` block entry at `(3, 0)`: the low digits differ, so the product vanishes. -/
private theorem tb_allTrue_three_zero :
    thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) 3 0 = 0 := by
  rw [thresholdBlockOp_allTrue_proj]
  simp only [blockOp, Fin.prod_univ_two]
  rw [show blockDigit 2 1 0 (3 : Fin (2 ^ (2 * 1))) = 1 from by decide,
    show blockDigit 2 1 0 (0 : Fin (2 ^ (2 * 1))) = 0 from by decide,
    show blockDigit 2 1 1 (3 : Fin (2 ^ (2 * 1))) = 1 from by decide,
    show blockDigit 2 1 1 (0 : Fin (2 ^ (2 * 1))) = 0 from by decide,
    proj_one_one_zero]
  simp

/-- All-`true` block entry at `(3, 3)`: every digit accepts, so the entry is `1`. -/
private theorem tb_allTrue_three_three :
    thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) 3 3 = 1 := by
  rw [thresholdBlockOp_allTrue_proj]
  simp only [blockOp, Fin.prod_univ_two]
  rw [show blockDigit 2 1 0 (3 : Fin (2 ^ (2 * 1))) = 1 from by decide,
    show blockDigit 2 1 1 (3 : Fin (2 ^ (2 * 1))) = 1 from by decide,
    proj_one_one_one]
  simp

/-- All-`true` block entry at `(2, 2)`: the low digit rejects, so the product vanishes. -/
private theorem tb_allTrue_two_two :
    thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) 2 2 = 0 := by
  rw [thresholdBlockOp_allTrue_proj]
  simp only [blockOp, Fin.prod_univ_two]
  rw [show blockDigit 2 1 0 (2 : Fin (2 ^ (2 * 1))) = 0 from by decide,
    show blockDigit 2 1 1 (2 : Fin (2 ^ (2 * 1))) = 1 from by decide,
    proj_one_zero_zero, proj_one_one_one]
  simp

/-- The sesquilinear form of the all-`true` threshold block over the one-qubit accepting
projector between point masses is the corresponding matrix entry. -/
private theorem star_single_dot_tb_mulVec_single (a b : Fin (2 ^ (2 * 1))) :
    star (Pi.single a (1 : ℂ)) ⬝ᵥ
        (thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) *ᵥ
          Pi.single b (1 : ℂ)) =
      thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) a b := by
  have hmul : thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) *ᵥ
      Pi.single b (1 : ℂ) =
      fun s => thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) s b := by
    funext s
    have hsum : (∑ t, thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true)
        s t * Pi.single (M := fun _ => ℂ) b 1 t) =
        thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) s b *
          Pi.single (M := fun _ => ℂ) b 1 b :=
      Finset.sum_eq_single b
        (fun t _ ht => by
          show thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) s t *
            Pi.single (M := fun _ => ℂ) b 1 t = 0
          rw [Pi.single_eq_of_ne (M := fun _ => ℂ) ht 1, mul_zero])
        (fun hb => by simp at hb)
    show (∑ t, thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) s t *
      Pi.single (M := fun _ => ℂ) b 1 t) =
      thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) s b
    rw [hsum]
    simp [Pi.single_eq_same]
  rw [hmul]
  have hdot : (∑ s, star (Pi.single (M := fun _ => ℂ) a 1 s) *
      thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) s b) =
      star (Pi.single (M := fun _ => ℂ) a 1 a) *
        thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) a b :=
    Finset.sum_eq_single a
      (fun s _ hs => by
        show star (Pi.single (M := fun _ => ℂ) a 1 s) *
          thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) s b = 0
        rw [Pi.single_eq_of_ne (M := fun _ => ℂ) hs 1]
        simp)
      (fun ha => by simp at ha)
  show (∑ s, star (Pi.single (M := fun _ => ℂ) a 1 s) *
    thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) s b) =
    thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) a b
  rw [hdot]
  simp [Pi.single_eq_same]

/-- Two copies of the empty verifier on empty input, witness width `1`, no ancillas, at
threshold `2`: the unnormalized witness `Pi.single 0 1 + Pi.single 3 1` on
`Fin (2 ^ (2 * 1))` has acceptance `1`, an acceptance weight rather than the probability of
a normalized state. -/
theorem k2_2_superposition_accepts_one :
    acceptProb (applyCircuit
        (([] : List Bool).length + 2 * 1 + kfoldAncilla 2 ([] : List Bool).length 0)
        (kfoldGates 2 2 ([] : List Bool).length 1 0 [])
        (tensorProd (tensorProd (basisState ([] : List Bool)) (Pi.single 0 1 + Pi.single 3 1))
          (zeroState (kfoldAncilla 2 ([] : List Bool).length 0)))) =
      1 := by
  have hgs : ∀ g ∈ ([] : List QGate), QGateWellFormed (([] : List Bool).length + 1 + 0) g := by
    simp
  have hN : 0 < ([] : List Bool).length + 1 + 0 := by decide
  rw [acceptProb_applyCircuit_kfoldGates hgs hN]
  simp only [Nat.cast_ofNat]
  have hQ : acceptOp [] 1 0 [] = acceptProjector 1 := acceptOp_nil_nil 1 0
  rw [hQ]
  have hT : thresholdOp 2 (acceptProjector 1) 2 =
      thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) := by
    unfold thresholdOp
    rw [filter_two_eq_singleton, Finset.sum_singleton]
  rw [hT, Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
    star_single_dot_tb_mulVec_single, star_single_dot_tb_mulVec_single,
    star_single_dot_tb_mulVec_single, star_single_dot_tb_mulVec_single,
    tb_allTrue_zero_zero, tb_allTrue_zero_three, tb_allTrue_three_zero,
    tb_allTrue_three_three]
  simp

#print axioms k2_2_superposition_accepts_one

/-- Two copies of the empty verifier on empty input, witness width `1`, no ancillas, at
threshold `2`: the witness `Pi.single 2 1` on `Fin (2 ^ (2 * 1))` has acceptance `0`. -/
theorem k2_2_second_bit_only_accepts_zero :
    acceptProb (applyCircuit
        (([] : List Bool).length + 2 * 1 + kfoldAncilla 2 ([] : List Bool).length 0)
        (kfoldGates 2 2 ([] : List Bool).length 1 0 [])
        (tensorProd (tensorProd (basisState ([] : List Bool)) (Pi.single 2 1))
          (zeroState (kfoldAncilla 2 ([] : List Bool).length 0)))) =
      0 := by
  have hgs : ∀ g ∈ ([] : List QGate), QGateWellFormed (([] : List Bool).length + 1 + 0) g := by
    simp
  have hN : 0 < ([] : List Bool).length + 1 + 0 := by decide
  rw [acceptProb_applyCircuit_kfoldGates hgs hN]
  simp only [Nat.cast_ofNat]
  have hQ : acceptOp [] 1 0 [] = acceptProjector 1 := acceptOp_nil_nil 1 0
  rw [hQ]
  have hT : thresholdOp 2 (acceptProjector 1) 2 =
      thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) := by
    unfold thresholdOp
    rw [filter_two_eq_singleton, Finset.sum_singleton]
  rw [hT, star_single_dot_tb_mulVec_single, tb_allTrue_two_two, Complex.zero_re]

#print axioms k2_2_second_bit_only_accepts_zero

/-- Two copies of the empty verifier on empty input, witness width `1`, no ancillas, at
threshold `2`: the witness `Pi.single 3 1` on `Fin (2 ^ (2 * 1))` has acceptance `1`. -/
theorem k2_2_both_bits_accept_one :
    acceptProb (applyCircuit
        (([] : List Bool).length + 2 * 1 + kfoldAncilla 2 ([] : List Bool).length 0)
        (kfoldGates 2 2 ([] : List Bool).length 1 0 [])
        (tensorProd (tensorProd (basisState ([] : List Bool)) (Pi.single 3 1))
          (zeroState (kfoldAncilla 2 ([] : List Bool).length 0)))) =
      1 := by
  have hgs : ∀ g ∈ ([] : List QGate), QGateWellFormed (([] : List Bool).length + 1 + 0) g := by
    simp
  have hN : 0 < ([] : List Bool).length + 1 + 0 := by decide
  rw [acceptProb_applyCircuit_kfoldGates hgs hN]
  simp only [Nat.cast_ofNat]
  have hQ : acceptOp [] 1 0 [] = acceptProjector 1 := acceptOp_nil_nil 1 0
  rw [hQ]
  have hT : thresholdOp 2 (acceptProjector 1) 2 =
      thresholdBlockOp (acceptProjector 1) (fun _ : Fin 2 => true) := by
    unfold thresholdOp
    rw [filter_two_eq_singleton, Finset.sum_singleton]
  rw [hT, star_single_dot_tb_mulVec_single, tb_allTrue_three_three, Complex.one_re]

#print axioms k2_2_both_bits_accept_one

/-- One copy at threshold `1` of the low-`X` verifier on input `[false]`, witness width `1`, no
ancillas, gate list `[(0, 1, QuantumGates.xLowEntries)]`: for every one-qubit witness `ψ`, with
the cast witness as in the one-copy corollary, acceptance equals `sqNorm ψ - acceptProb` of the
standard initial state. -/
theorem k2_3_one_copy_xLow (ψ : Fin (2 ^ 1) → ℂ) :
    acceptProb (applyCircuit ([false].length + 1 * 1 + kfoldAncilla 1 [false].length 0)
        (kfoldGates 1 1 [false].length 1 0 [(0, 1, QuantumGates.xLowEntries)])
        (tensorProd (tensorProd (basisState [false])
          (fun s => ψ (Fin.cast (by rw [Nat.one_mul]) s)))
          (zeroState (kfoldAncilla 1 [false].length 0)))) =
      sqNorm ψ - acceptProb (tensorProd (tensorProd (basisState [false]) ψ) (zeroState 0)) := by
  have hgs : ∀ g ∈ [(0, 1, QuantumGates.xLowEntries)],
      QGateWellFormed ([false].length + 1 + 0) g := by
    intro g hg
    simp at hg
    subst hg
    exact QuantumGates.qGateWellFormed_onLow QuantumGates.xGate
      QuantumGates.xGate_unitary (by norm_num) (by decide)
  have hN : 0 < [false].length + 1 + 0 := by decide
  rw [acceptProb_applyCircuit_kfoldGates_one hgs hN ψ]
  have hcirc : ∀ (N : ℕ) (g : QGate) (v : Fin (2 ^ N) → ℂ),
      applyCircuit N [g] v = applyGate N g v := fun _ _ _ => rfl
  rw [hcirc]
  have hN2 : 2 ≤ [false].length + 1 + 0 := by decide
  rw [acceptProb_applyGate_xLow hN2]
  have hsq : sqNorm (tensorProd (tensorProd (basisState [false]) ψ) (zeroState 0)) =
      sqNorm ψ := by
    rw [sqNorm_tensorProd, sqNorm_tensorProd, sqNorm_basisState, sqNorm_zeroState,
      one_mul, mul_one]
  rw [hsq]

#print axioms k2_3_one_copy_xLow

/-- Amplified soundness at `18` copies, threshold `9`: for a well-formed verifier on a nonzero
register, if every unit witness is accepted by one copy with probability at most `1 / 3`, then
every unit entangled witness on `18 * m` qubits is accepted by the amplified verifier with
probability at most `1 / 2`. -/
theorem k2_5_amplified_sound {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hN : 0 < x.length + m + a)
    (hsound : ∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 →
      acceptProb (applyCircuit (x.length + m + a) gs
        (tensorProd (tensorProd (basisState x) ψ) (zeroState a))) ≤ 1 / 3)
    (Ψ : Fin (2 ^ (18 * m)) → ℂ) (hΨ : sqNorm Ψ = 1) :
    acceptProb (applyCircuit (x.length + 18 * m + kfoldAncilla 18 x.length a)
        (kfoldGates 18 9 x.length m a gs)
        (tensorProd (tensorProd (basisState x) Ψ)
          (zeroState (kfoldAncilla 18 x.length a)))) ≤
      1 / 2 := by
  rw [acceptProb_applyCircuit_kfoldGates hgs hN Ψ]
  have h9 : ((9 : ℕ) : ℝ) = ((18 : ℕ) : ℝ) * (2 / 3 + 1 / 3) / 2 := by norm_num
  rw [h9]
  have h := acceptOp_amplify_sound (k := 18) (p := 1) (c := 2 / 3) (s := 1 / 3)
    hgs (by norm_num) (by norm_num) hsound Ψ hΨ
  norm_num at h ⊢
  exact h

#print axioms k2_5_amplified_sound

/-- Amplified completeness at `18` copies, threshold `9`: for a well-formed verifier on a nonzero
register, if one unit witness is accepted by one copy with probability at least `2 / 3`, then its
`18`-fold block product is accepted by the amplified verifier with probability at least `1 / 2`. -/
theorem k2_5_amplified_complete {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hN : 0 < x.length + m + a)
    (ψ : Fin (2 ^ m) → ℂ) (hψ : sqNorm ψ = 1)
    (hc : 2 / 3 ≤ acceptProb (applyCircuit (x.length + m + a) gs
      (tensorProd (tensorProd (basisState x) ψ) (zeroState a)))) :
    1 / 2 ≤ acceptProb (applyCircuit (x.length + 18 * m + kfoldAncilla 18 x.length a)
        (kfoldGates 18 9 x.length m a gs)
        (tensorProd (tensorProd (basisState x) (blockProd (fun _ : Fin 18 => ψ)))
          (zeroState (kfoldAncilla 18 x.length a)))) := by
  rw [acceptProb_applyCircuit_kfoldGates hgs hN]
  have h9 : ((9 : ℕ) : ℝ) = ((18 : ℕ) : ℝ) * (2 / 3 + 1 / 3) / 2 := by norm_num
  rw [h9]
  have h := acceptOp_amplify_complete (k := 18) (p := 1) (c := 2 / 3) (s := 1 / 3)
    hgs (by norm_num) (by norm_num) ψ hψ hc
  norm_num at h ⊢
  exact h

#print axioms k2_5_amplified_complete

end CslibTest.Complexity.Classes.QMA
