/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.KFoldCircuit

/-!
# Tests: the k-fold threshold verifier circuit
-/

@[expose] public section

namespace CslibTest.Complexity.Classes.QMA

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA

#print axioms kfoldCopyPos_injOn
#print axioms kfoldCopyPos_mem
#print axioms kfoldCopyPos_ne
#print axioms kfoldCounterLayout_injective
#print axioms kfoldCounterLayout_lt
#print axioms kfoldGates_wellFormed
#print axioms acceptProb_applyCircuit_thresholdCounterGates_outputSwap
#print axioms applyCircuit_kfoldFanoutGates

/-- K1-1 copy positions at `k = 2`, `n = 1`, `m = 1`, `a = 1`: copy 0 sends
`0, 1, 2` to `3, 1, 4` and copy 1 sends `0, 1, 2` to `5, 2, 6`. No hypotheses. -/
theorem k1_copy_positions :
    kfoldCopyPos 2 1 1 1 0 0 = 3 ∧
      kfoldCopyPos 2 1 1 1 0 1 = 1 ∧
      kfoldCopyPos 2 1 1 1 0 2 = 4 ∧
      kfoldCopyPos 2 1 1 1 1 0 = 5 ∧
      kfoldCopyPos 2 1 1 1 1 1 = 2 ∧
      kfoldCopyPos 2 1 1 1 1 2 = 6 := by
  decide

#print axioms k1_copy_positions

/-- K1-1 counter layout at `k = 2`, `n = 1`, `m = 1`, `a = 1`: inputs at `3, 5`,
target at `10`, work cells at `7, 8, 9`. No hypotheses. -/
theorem k1_counter_layout :
    kfoldCounterLayout 2 1 1 1 ⟨0, by decide⟩ = 3 ∧
      kfoldCounterLayout 2 1 1 1 ⟨1, by decide⟩ = 5 ∧
      kfoldCounterLayout 2 1 1 1 ⟨2, by decide⟩ = 10 ∧
      kfoldCounterLayout 2 1 1 1 ⟨3, by decide⟩ = 7 ∧
      kfoldCounterLayout 2 1 1 1 ⟨4, by decide⟩ = 8 ∧
      kfoldCounterLayout 2 1 1 1 ⟨5, by decide⟩ = 9 := by
  decide

#print axioms k1_counter_layout

/-- K1-2 layout injectivity at `k = 2`, `n = 1`, `m = 1`, `a = 1`, by deciding the
`Fin 6 → ℕ` function. No hypotheses. -/
theorem k1_layout_injective :
    Function.Injective (kfoldCounterLayout 2 1 1 1) := by
  decide

#print axioms k1_layout_injective

/-- K1-2 degenerate failure at `k = 2`, `n = m = a = 0`: both counter inputs sit at
position `0`, so the layout is not injective and `0 < n + m + a` is necessary. -/
theorem k1_layout_degenerate :
    ¬ Function.Injective (kfoldCounterLayout 2 0 0 0) := by
  intro h
  have heq : kfoldCounterLayout 2 0 0 0 ⟨0, by decide⟩ =
      kfoldCounterLayout 2 0 0 0 ⟨1, by decide⟩ := by
    decide
  have hcon := h heq
  exact absurd (congrArg Fin.val hcon) (by decide)

#print axioms k1_layout_degenerate

/-- K1-3 shared injectivity at `k = 2`, `n = 1`, `m = 1`, `a = 1`, from
`kfoldCounterLayout_injective` with `0 < 1 + 1 + 1`. -/
private theorem k1_readout_inj :
    Function.Injective (kfoldCounterLayout 2 1 1 1) :=
  kfoldCounterLayout_injective (k := 2) (n := 1) (m := 1) (a := 1) (by decide)

/-- K1-3 shared range bound: every layout value is below `11`, from
`kfoldCounterLayout_lt`. -/
private theorem k1_readout_lt :
    ∀ i, kfoldCounterLayout 2 1 1 1 i < 11 :=
  fun i => kfoldCounterLayout_lt (k := 2) (n := 1) (m := 1) (a := 1) i

/-- K1-3 shared target fact: the counter target sits at `10`, hence positive. -/
private theorem k1_readout_tgt :
    0 < kfoldCounterLayout 2 1 1 1
      (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2)) := by
  decide

/-- K1-3 shared support fact: `Pi.single 8 1` vanishes whenever the target or a work
cell is set, since its support `8` has bits `7, 8, 9, 10` clear. -/
private theorem k1_readout_vanish :
    ∀ s : Fin (2 ^ 11),
      (qBit (kfoldCounterLayout 2 1 1 1
        (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2))) s.val = 1 ∨
        ∃ j : Fin (QuantumGates.thresholdWork 2),
          qBit (kfoldCounterLayout 2 1 1 1 (Fin.natAdd (2 + 1) j)) s.val = 1) →
      Pi.single (M := fun _ => ℂ) (8 : Fin (2 ^ 11)) 1 s = 0 := by
  intro s h
  by_cases hs : s = 8
  · subst hs
    exfalso
    rcases h with h | h
    · have hne : qBit (kfoldCounterLayout 2 1 1 1
          (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2))) 8 ≠ 1 := by
        decide
      exact hne h
    · obtain ⟨j, hj⟩ := h
      have hne : ∀ j : Fin (QuantumGates.thresholdWork 2),
          qBit (kfoldCounterLayout 2 1 1 1 (Fin.natAdd (2 + 1) j)) 8 ≠ 1 := by
        decide
      exact hne j hj
  · exact Pi.single_eq_of_ne hs _

/-- K1-3 shared count: on support `8` exactly one counter input (position `3`) is set,
so the acceptance count is `1`. -/
private theorem k1_readout_count :
    acceptCount (fun i : Fin 2 => decide (qBit
        (kfoldCounterLayout 2 1 1 1 (Fin.castAdd (QuantumGates.thresholdWork 2)
          (Fin.castSucc i))) (8 : Fin (2 ^ 11)).val = 1)) = 1 := by
  simp only [acceptCount, Fin.sum_univ_two]
  have hb0 : qBit (kfoldCounterLayout 2 1 1 1
      (Fin.castAdd (QuantumGates.thresholdWork 2) 0)) 8 = 1 := by
    decide
  have hb1 : qBit (kfoldCounterLayout 2 1 1 1
      (Fin.castAdd (QuantumGates.thresholdWork 2) 1)) 8 = 0 := by
    decide
  simp [hb0, hb1]

/-- K1-3 readout at `k = 2`, `T = 0`, on the basis state with exactly input 0 set
(`Pi.single 8 1` over `N = 11`): acceptance `1`. Uses `k1_readout_inj`,
`k1_readout_lt`, `k1_readout_tgt`, `k1_readout_vanish`, `k1_readout_count`, and
`acceptProb_applyCircuit_thresholdCounterGates_outputSwap`. -/
theorem k1_readout_zero :
    acceptProb (applyCircuit 11 (QuantumGates.thresholdCounterGates 2 0
        (kfoldCounterLayout 2 1 1 1) ++
        [outputSwap (kfoldCounterLayout 2 1 1 1
          (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2)))])
      (Pi.single (8 : Fin (2 ^ 11)) (1 : ℂ))) = 1 := by
  rw [acceptProb_applyCircuit_thresholdCounterGates_outputSwap k1_readout_inj
    k1_readout_lt k1_readout_tgt _ k1_readout_vanish]
  rw [Finset.sum_eq_single_of_mem (8 : Fin (2 ^ 11)) (Finset.mem_univ _)]
  · rw [k1_readout_count, ite_eq_left (by norm_num : ((0 : ℕ) : ℝ) ≤ 1),
      Pi.single_eq_same]
    simp
  · intro b _ hb
    have hz : Pi.single (M := fun _ => ℂ) (8 : Fin (2 ^ 11)) 1 b = 0 :=
      Pi.single_eq_of_ne hb _
    rw [hz]
    simp

#print axioms k1_readout_zero

/-- K1-3 readout at `k = 2`, `T = 1`, on the basis state with exactly input 0 set
(`Pi.single 8 1` over `N = 11`): acceptance `1`. Uses `k1_readout_inj`,
`k1_readout_lt`, `k1_readout_tgt`, `k1_readout_vanish`, `k1_readout_count`, and
`acceptProb_applyCircuit_thresholdCounterGates_outputSwap`. -/
theorem k1_readout_one :
    acceptProb (applyCircuit 11 (QuantumGates.thresholdCounterGates 2 1
        (kfoldCounterLayout 2 1 1 1) ++
        [outputSwap (kfoldCounterLayout 2 1 1 1
          (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2)))])
      (Pi.single (8 : Fin (2 ^ 11)) (1 : ℂ))) = 1 := by
  rw [acceptProb_applyCircuit_thresholdCounterGates_outputSwap k1_readout_inj
    k1_readout_lt k1_readout_tgt _ k1_readout_vanish]
  rw [Finset.sum_eq_single_of_mem (8 : Fin (2 ^ 11)) (Finset.mem_univ _)]
  · rw [k1_readout_count, ite_eq_left (by norm_num : ((1 : ℕ) : ℝ) ≤ 1),
      Pi.single_eq_same]
    simp
  · intro b _ hb
    have hz : Pi.single (M := fun _ => ℂ) (8 : Fin (2 ^ 11)) 1 b = 0 :=
      Pi.single_eq_of_ne hb _
    rw [hz]
    simp

#print axioms k1_readout_one

/-- K1-3 readout at `k = 2`, `T = 2`, on the basis state with exactly input 0 set
(`Pi.single 8 1` over `N = 11`): acceptance `0`. Uses `k1_readout_inj`,
`k1_readout_lt`, `k1_readout_tgt`, `k1_readout_vanish`, `k1_readout_count`, and
`acceptProb_applyCircuit_thresholdCounterGates_outputSwap`. -/
theorem k1_readout_two :
    acceptProb (applyCircuit 11 (QuantumGates.thresholdCounterGates 2 2
        (kfoldCounterLayout 2 1 1 1) ++
        [outputSwap (kfoldCounterLayout 2 1 1 1
          (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2)))])
      (Pi.single (8 : Fin (2 ^ 11)) (1 : ℂ))) = 0 := by
  rw [acceptProb_applyCircuit_thresholdCounterGates_outputSwap k1_readout_inj
    k1_readout_lt k1_readout_tgt _ k1_readout_vanish]
  rw [Finset.sum_eq_single_of_mem (8 : Fin (2 ^ 11)) (Finset.mem_univ _)]
  · rw [k1_readout_count, ite_eq_right (by norm_num : ¬ ((2 : ℕ) : ℝ) ≤ 1)]
  · intro b _ hb
    have hz : Pi.single (M := fun _ => ℂ) (8 : Fin (2 ^ 11)) 1 b = 0 :=
      Pi.single_eq_of_ne hb _
    rw [hz]
    simp

#print axioms k1_readout_two

/-- K1-3 readout at `k = 2`, `T = 3`, on the basis state with exactly input 0 set
(`Pi.single 8 1` over `N = 11`): acceptance `0`. Uses `k1_readout_inj`,
`k1_readout_lt`, `k1_readout_tgt`, `k1_readout_vanish`, `k1_readout_count`, and
`acceptProb_applyCircuit_thresholdCounterGates_outputSwap`. -/
theorem k1_readout_three :
    acceptProb (applyCircuit 11 (QuantumGates.thresholdCounterGates 2 3
        (kfoldCounterLayout 2 1 1 1) ++
        [outputSwap (kfoldCounterLayout 2 1 1 1
          (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2)))])
      (Pi.single (8 : Fin (2 ^ 11)) (1 : ℂ))) = 0 := by
  rw [acceptProb_applyCircuit_thresholdCounterGates_outputSwap k1_readout_inj
    k1_readout_lt k1_readout_tgt _ k1_readout_vanish]
  rw [Finset.sum_eq_single_of_mem (8 : Fin (2 ^ 11)) (Finset.mem_univ _)]
  · rw [k1_readout_count, ite_eq_right (by norm_num : ¬ ((3 : ℕ) : ℝ) ≤ 1)]
  · intro b _ hb
    have hz : Pi.single (M := fun _ => ℂ) (8 : Fin (2 ^ 11)) 1 b = 0 :=
      Pi.single_eq_of_ne hb _
    rw [hz]
    simp

#print axioms k1_readout_three

/-- K1-4 fan-out at `k = 2`, `n = 2`, `m = 0`, `a = 0` (`N = 10`) on the input pattern
`basisState [true, false]`: the amplitude moves from index `1` to index `21`, whose
slot bits read `1, 0` in copy 0 (positions `2, 3`) and `1, 0` in copy 1 (positions
`4, 5`). Uses `applyCircuit_kfoldFanoutGates`. -/
theorem k1_fanout_slots :
    applyCircuit (2 + 2 * 0 + kfoldAncilla 2 2 0) (kfoldFanoutGates 2 2 0 0)
        (tensorProd (basisState [true, false])
          (basisState [false, false, false, false, false, false, false, false]))
        (21 : Fin (2 ^ 10)) = 1 ∧
      qBit 2 21 = 1 ∧ qBit 3 21 = 0 ∧ qBit 4 21 = 1 ∧ qBit 5 21 = 0 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  have hcirc := applyCircuit_kfoldFanoutGates (k := 2) (n := 2) (m := 0) (a := 0)
    (tensorProd (basisState [true, false])
      (basisState [false, false, false, false, false, false, false, false]))
    (21 : Fin (2 ^ 10))
  rw [hcirc]
  have hF : (((List.range 2).flatMap fun i => (List.range 2).map fun q =>
      (q, kfoldCopyPos 2 2 0 0 i q)).foldr
      (fun p t => QuantumGates.cnotIndex (2 + 2 * 0 + kfoldAncilla 2 2 0) p.1 p.2 t)
      (21 : Fin (2 ^ 10))) = (1 : Fin (2 ^ 10)) := by
    rfl
  rw [hF]
  show (if (1 : ℕ) % 2 ^ 2 = qNumOf [true, false] then (1 : ℂ) else 0) *
      (if (1 : ℕ) / 2 ^ 2 =
        qNumOf [false, false, false, false, false, false, false, false]
        then (1 : ℂ) else 0) = 1
  rw [show qNumOf [true, false] = 1 from by decide,
    show qNumOf [false, false, false, false, false, false, false, false] = 0
      from by decide]
  norm_num

#print axioms k1_fanout_slots

end CslibTest.Complexity.Classes.QMA
