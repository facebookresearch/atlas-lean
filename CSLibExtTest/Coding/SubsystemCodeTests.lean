/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.SubsystemCode

@[expose] public section

/-!
# Tests for subsystem codes

* The noiseless channel, with the single Kraus operator `1`, is correctable on any subsystem: the
  identity recovery keeps `ρ_B`.
* Shor's code with gauge qubits has `4` stabilizer generators, `4` gauge qubits and `1` logical
  qubit, and `4 + 4 + 1 = 9`.
* `i` lies in its gauge group.
* Its first gauge pair anticommutes, `g_1^x g_1^z = -g_1^z g_1^x`, while `g_1^x` commutes with
  `g_2^z`; its logical pair anticommutes.
* Its logical `X̄` lies in the normalizer: it commutes with the four stabilizer generators, hence
  with the stabilizer group they generate.
-/

namespace Cslib.CodingTheory.SubsystemCode.Tests

open scoped Matrix Kronecker
open Cslib.CodingTheory Cslib.CodingTheory.SubsystemCode

example {m α β : Type*} [Fintype m] [DecidableEq m] [Fintype α] [Fintype β]
    (V : Matrix m (α × β) ℂ) :
    IsCorrectableOnSubsystem V (fun _ : Unit => (1 : Matrix m m ℂ)) :=
  ⟨1, fun _ => 1, by simp, fun _ ρB _ _ hB htB => ⟨ρB, hB, htB, by simp⟩⟩

example : shorGaugeCode.s = 4 ∧ shorGaugeCode.r = 4 ∧ shorGaugeCode.k = 1 :=
  ⟨rfl, rfl, rfl⟩

example : shorGaugeCode.s + shorGaugeCode.r + shorGaugeCode.k = 9 := rfl

example : (⟨1, 0, 0⟩ : PauliGroup 9) ∈ shorGaugeCode.gaugeGroup :=
  Subgroup.subset_closure
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_singleton _))))

example : shorGaugeCode.gaugeX (0 : Fin 4) * shorGaugeCode.gaugeZ (0 : Fin 4) =
    ⟨2, 0, 0⟩ * (shorGaugeCode.gaugeZ (0 : Fin 4) * shorGaugeCode.gaugeX (0 : Fin 4)) :=
  PauliGroup.ext (by decide) (by decide) (by decide)

example : shorGaugeCode.gaugeX (0 : Fin 4) * shorGaugeCode.gaugeZ (1 : Fin 4) =
    shorGaugeCode.gaugeZ (1 : Fin 4) * shorGaugeCode.gaugeX (0 : Fin 4) :=
  PauliGroup.ext (by decide) (by decide) (by decide)

example : shorGaugeCode.logicalX (0 : Fin 1) * shorGaugeCode.logicalZ (0 : Fin 1) =
    ⟨2, 0, 0⟩ * (shorGaugeCode.logicalZ (0 : Fin 1) * shorGaugeCode.logicalX (0 : Fin 1)) := by
  decide

example : shorGaugeCode.logicalX (0 : Fin 1) ∈ shorGaugeCode.normalizer := by
  have hparts : ∀ j, (shorGaugeCode.stab j * shorGaugeCode.logicalX (0 : Fin 1)).phase =
        (shorGaugeCode.logicalX (0 : Fin 1) * shorGaugeCode.stab j).phase ∧
      (shorGaugeCode.stab j * shorGaugeCode.logicalX (0 : Fin 1)).x =
        (shorGaugeCode.logicalX (0 : Fin 1) * shorGaugeCode.stab j).x ∧
      (shorGaugeCode.stab j * shorGaugeCode.logicalX (0 : Fin 1)).z =
        (shorGaugeCode.logicalX (0 : Fin 1) * shorGaugeCode.stab j).z := by
    decide
  have hgen : shorGaugeCode.logicalX (0 : Fin 1) ∈
      Subgroup.centralizer (Set.range shorGaugeCode.stab) := by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    exact PauliGroup.ext (hparts j).1 (hparts j).2.1 (hparts j).2.2
  rw [StabilizerSubsystemCode.normalizer, StabilizerSubsystemCode.stabilizer,
    Subgroup.centralizer_closure]
  exact hgen

end Cslib.CodingTheory.SubsystemCode.Tests
