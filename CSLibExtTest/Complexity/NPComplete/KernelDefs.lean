/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KernelDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.Kernel

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : KernelInstance) :
    kernelDec (bitEncode i) = true ↔ WellFormed i ∧ KernelFeasible i := by
  simp [kernelDec, bitDecode_bitEncode]

/-- The arc `0 → 1`. -/
private abbrev arc : KernelInstance := (2, [(0, 1)])

/-- The directed triangle `0 → 1 → 2 → 0`. -/
private abbrev cycle3 : KernelInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The sink `{1}` is a kernel of the arc `0 → 1`. -/
private theorem arc_feasible : KernelFeasible arc := by
  refine ⟨{1}, fun u hu v hv => ?_, fun u hu => ⟨1, by simp, ?_⟩⟩
  · simp only [Finset.mem_singleton] at hu hv
    subst hu hv
    simp [Graph]
  · have : u = 0 := by
      fin_cases u
      · rfl
      · simp at hu
    subst this
    simp [Graph]

/-- The directed triangle has no kernel: a kernel holds at most one of its vertices, and the
vertex before it in the cycle has no arc into it. -/
private theorem cycle3_not_feasible : ¬ KernelFeasible cycle3 := by
  rintro ⟨S, hind, hdom⟩
  have cyc : ∀ a b c : Fin 3, a ∈ S → (Graph cycle3).Adj a b → (Graph cycle3).Adj c a →
      (∀ v, (Graph cycle3).Adj b v → v = c) → False := by
    intro a b c ha hab hca hb
    have hbS : b ∉ S := fun h => hind a ha b h hab
    obtain ⟨v, hv, hbv⟩ := hdom b hbS
    rw [hb v hbv] at hv
    exact hind c hv a ha hca
  obtain ⟨u, hu⟩ : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨v, hv, -⟩ := hdom 0 (by simp [h])
    simp [h] at hv
  fin_cases u
  · exact cyc 0 1 2 hu (by simp [Graph]) (by simp [Graph]) fun v hv => by
      fin_cases v <;> simp_all [Graph]
  · exact cyc 1 2 0 hu (by simp [Graph]) (by simp [Graph]) fun v hv => by
      fin_cases v <;> simp_all [Graph]
  · exact cyc 2 0 1 hu (by simp [Graph]) (by simp [Graph]) fun v hv => by
      fin_cases v <;> simp_all [Graph]

/-- The decision problem accepts the arc `0 → 1`. -/
example : kernelDec (bitEncode arc) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, arc_feasible⟩

/-- It rejects the directed triangle, a well-formed digraph with no kernel. -/
example : WellFormed cycle3 ∧ kernelDec (bitEncode cycle3) = false :=
  ⟨by unfold WellFormed; decide, by simp [kernelDec, bitDecode_bitEncode, cycle3_not_feasible]⟩

/-- It rejects a malformed feasible instance: with a loop at `0` and the arc `0 → 1`, the set
`{1}` is still a kernel, and only the no-loop requirement rejects it. -/
example : KernelFeasible ((2, [(0, 0), (0, 1)]) : KernelInstance) ∧
    kernelDec (bitEncode ((2, [(0, 0), (0, 1)]) : KernelInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 0), (0, 1)]) : KernelInstance) := by unfold WellFormed; decide
  refine ⟨⟨{1}, fun u hu v hv => ?_, fun u hu => ⟨1, by simp, ?_⟩⟩, by
    simp [kernelDec, bitDecode_bitEncode, hw]⟩
  · simp only [Finset.mem_singleton] at hu hv
    subst hu hv
    simp [Graph]
  · have : u = 0 := by
      fin_cases u
      · rfl
      · simp at hu
    subst this
    simp [Graph]

/-- Malformed: an arc out of range. -/
example : ¬ WellFormed ((2, [(0, 2)]) : KernelInstance) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : kernelDec [true] = false := by
  have h : bitDecode (α := KernelInstance) [true] = none := rfl
  simp [kernelDec, h]

end MetaMathlibExt.Complexity.NPComplete.Kernel
