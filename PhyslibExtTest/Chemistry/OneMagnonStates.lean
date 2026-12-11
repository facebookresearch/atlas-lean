/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Chemistry.OneMagnonStates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Four-site one-magnon tests

Concrete polarized, hopping, momentum, basis, ground-energy and dispersion consequences of
`PhyslibExt.Physics.one_magnon_states` for four sites with positive and negative unit coupling.
-/

open scoped BigOperators Topology

namespace PhyslibExtTest.Chemistry.OneMagnonStates

private abbrev Config := ZMod 4 → Fin 2
private abbrev SpinSpace := EuclideanSpace ℂ Config

private noncomputable def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJx 2,
    PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJy 2,
    PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJz 2]

private noncomputable def site (B : Matrix (Fin 2) (Fin 2) ℂ) (n : ZMod 4) :
    Matrix Config Config ℂ :=
  Matrix.of fun s t => B (s n) (t n) *
    ∏ j ∈ Finset.univ.erase n, (if s j = t j then 1 else 0)

private noncomputable def H : SpinSpace →ₗ[ℂ] SpinSpace :=
  letI : DecidableEq Config := Classical.decEq _
  Matrix.toEuclideanLin ((-((1 : ℝ) : ℂ) / 2) •
    ∑ n : ZMod 4, ∑ j : Fin 3, site (pauli j) n * site (pauli j) (n + 1))

private noncomputable def antiferromagneticH : SpinSpace →ₗ[ℂ] SpinSpace :=
  letI : DecidableEq Config := Classical.decEq _
  Matrix.toEuclideanLin ((-((-1 : ℝ) : ℂ) / 2) •
    ∑ n : ZMod 4, ∑ j : Fin 3, site (pauli j) n * site (pauli j) (n + 1))

private noncomputable def polarized : SpinSpace :=
  letI : DecidableEq Config := Classical.decEq _
  EuclideanSpace.single (fun _ => 0) 1

private noncomputable def flip (m : ZMod 4) : SpinSpace :=
  letI : DecidableEq Config := Classical.decEq _
  EuclideanSpace.single (fun n => if n = m then 1 else 0) 1

private noncomputable def W : Submodule ℂ SpinSpace := Submodule.span ℂ (Set.range flip)

private noncomputable def wave (k : ℝ) : SpinSpace :=
  ((Real.sqrt (4 : ℝ) : ℂ)⁻¹) •
    ∑ m : ZMod 4, Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) • flip m

private noncomputable def momentum (q : ZMod 4) : ℝ := 2 * Real.pi * (q.val : ℝ) / 4

private noncomputable def Eg : ℝ := -(4 : ℝ) * 1 / 2

private noncomputable def energy (k : ℝ) : ℝ := Eg + 2 * 1 * (1 - Real.cos k)

private lemma four_site_facts :
    polarized ≠ 0 ∧ H polarized = (Eg : ℂ) • polarized ∧
    (∀ m : ZMod 4, H (flip m) = ((Eg + 2 * 1 : ℝ) : ℂ) • flip m -
      ((1 : ℝ) : ℂ) • (flip (m + 1) + flip (m - 1))) ∧
    (∀ v ∈ W, H v ∈ W) ∧
    (∀ q : ℤ, let k := 2 * Real.pi * (q : ℝ) / 4
      wave k ≠ 0 ∧ H (wave k) = (energy k : ℂ) • wave k) ∧
    (Orthonormal ℂ (fun q : ZMod 4 => wave (momentum q)) ∧
      Submodule.span ℂ (Set.range (fun q : ZMod 4 => wave (momentum q))) = W ∧
      Function.Injective (fun q : ZMod 4 => wave (momentum q)) ∧ Fintype.card (ZMod 4) = 4) ∧
    (IsLeast {E : ℝ | ∃ v : SpinSpace, v ≠ 0 ∧ H v = (E : ℂ) • v} Eg ∧
      (∀ k : ℝ, Eg ≤ energy k ∧ energy k ≤ Eg + 4 * 1) ∧
      Filter.Tendsto (fun k : ℝ => 2 * 1 * (1 - Real.cos k) / k ^ 2) (𝓝[≠] 0) (𝓝 1)) := by
  have h := PhyslibExt.Physics.one_magnon_states 4 (by decide) 1
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2 (by norm_num)⟩

private theorem polarized_eigenstate : polarized ≠ 0 ∧ H polarized = (-2 : ℂ) • polarized := by
  have h := four_site_facts.2.1
  norm_num [Eg] at h
  exact ⟨four_site_facts.1, by simpa only [neg_smul] using h⟩

private theorem periodic_hopping : H (flip 0) = -(flip 1 + flip 3) := by
  have h := four_site_facts.2.2.1 0
  norm_num [Eg] at h
  simpa only [show (-1 : ZMod 4) = 3 by decide, neg_add, add_comm] using h

private theorem invariant_subspace : ∀ v ∈ W, H v ∈ W := four_site_facts.2.2.2.1

private theorem nonzero_momentum : wave (Real.pi / 2) ≠ 0 ∧ H (wave (Real.pi / 2)) = 0 := by
  have h := four_site_facts.2.2.2.2.1 1
  dsimp only at h
  norm_num only [Int.cast_one, mul_one] at h
  rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring] at h
  norm_num [energy, Eg] at h
  exact h

private theorem antiferromagnetic_polarized_eigenstate :
    polarized ≠ 0 ∧ antiferromagneticH polarized = (2 : ℂ) • polarized := by
  have h := PhyslibExt.Physics.one_magnon_states 4 (by decide) (-1)
  have hp := h.2.1
  change antiferromagneticH polarized = ((-(4 : ℝ) * (-1) / 2 : ℝ) : ℂ) • polarized at hp
  norm_num at hp
  exact ⟨h.1, hp⟩

private theorem antiferromagnetic_nonzero_momentum :
    wave (Real.pi / 2) ≠ 0 ∧ antiferromagneticH (wave (Real.pi / 2)) = 0 := by
  have h := (PhyslibExt.Physics.one_magnon_states 4 (by decide) (-1)).2.2.2.2.1 1
  dsimp only at h
  simp only [Int.cast_one, mul_one] at h
  change wave (2 * Real.pi / 4) ≠ 0 ∧
    antiferromagneticH (wave (2 * Real.pi / 4)) =
      ((-(4 : ℝ) * (-1) / 2 + 2 * (-1) * (1 - Real.cos (2 * Real.pi / 4)) : ℝ) :
        ℂ) • wave (2 * Real.pi / 4) at h
  rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring] at h
  norm_num at h
  exact h

private theorem fourier_basis : Orthonormal ℂ (fun q : ZMod 4 => wave (momentum q)) ∧
    Submodule.span ℂ (Set.range (fun q : ZMod 4 => wave (momentum q))) = W ∧
    wave (momentum 1) ≠ wave (momentum 2) ∧ Fintype.card (ZMod 4) = 4 := by
  have h := four_site_facts.2.2.2.2.2.1
  exact ⟨h.1, h.2.1, fun he => (by decide : (1 : ZMod 4) ≠ 2) (h.2.2.1 he), h.2.2.2⟩

private theorem ground_energy :
    IsLeast {E : ℝ | ∃ v : SpinSpace, v ≠ 0 ∧ H v = (E : ℂ) • v} (-2) := by
  have h := four_site_facts.2.2.2.2.2.2.1
  norm_num [Eg] at h
  exact h

private theorem dispersion : (∀ k : ℝ, -2 ≤ -2 + 2 * (1 - Real.cos k) ∧
    -2 + 2 * (1 - Real.cos k) ≤ 2) ∧
    Filter.Tendsto (fun k : ℝ => 2 * (1 - Real.cos k) / k ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  have h := four_site_facts.2.2.2.2.2.2.2
  norm_num [energy, Eg] at h
  refine ⟨?_, h.2⟩
  intro k
  have hk := h.1 k
  constructor <;> linarith [hk.1, hk.2]

end PhyslibExtTest.Chemistry.OneMagnonStates
