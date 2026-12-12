/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.BoltzmannFluxDistribution
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Tests for Boltzmann flux distributions: the unit interval with zero stoichiometry,
dimension one, uniform density at inverse temperature zero and normalized positive
density at inverse temperature one; and the diagonal segment in two-flux space cut out
by a nonzero stoichiometry, of dimension one, with its partition value, uniform mean
growth, entropy and information cost at inverse temperature zero. -/

namespace DomainsTest.Biology.BoltzmannFluxDistribution

open MeasureTheory
open MathlibExt.Biology.Dynamics.SystemsBiology
open Matrix
/-- Zero stoichiometric matrix on one metabolite and reaction. -/
private def S0 : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Lower flux bounds zero. -/
private def l0 : Fin 1 → ℝ := fun _ => 0

/-- Upper flux bounds one. -/
private def u0 : Fin 1 → ℝ := fun _ => 1

/-- Biomass coefficients one. -/
private def xi0 : Fin 1 → ℝ := fun _ => 1

private theorem hlu0 : l0 ≤ u0 := by
  intro i
  simp [l0, u0]

private theorem hP0 : (fbaFeasible S0 l0 u0 0).Nonempty := by
  refine ⟨l0, ?_, le_rfl, hlu0⟩
  simp [S0]

private theorem hdim0 : Module.finrank ℝ
    (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹'
      fbaFeasible S0 l0 u0 0)).direction = 1 := by
  have hu0mem : u0 ∈ fbaFeasible S0 l0 u0 0 := by
    refine ⟨?_, hlu0, le_rfl⟩
    simp [S0]
  have hl0mem : l0 ∈ fbaFeasible S0 l0 u0 0 := by
    refine ⟨?_, le_rfl, hlu0⟩
    simp [S0]
  have ha_mem : (WithLp.toLp 2 u0 : EuclideanSpace ℝ (Fin 1)) ∈
      (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹'
        fbaFeasible S0 l0 u0 0 := by
    simpa using hu0mem
  have hb_mem : (WithLp.toLp 2 l0 : EuclideanSpace ℝ (Fin 1)) ∈
      (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹'
        fbaFeasible S0 l0 u0 0 := by
    simpa using hl0mem
  have hlu_ne : l0 ≠ u0 := by
    intro h
    have h0 : l0 0 ≠ u0 0 := by simp [l0, u0]
    exact h0 (congrArg (fun f => f 0) h)
  have hab_ne : (WithLp.toLp 2 u0 : EuclideanSpace ℝ (Fin 1)) ≠
      (WithLp.toLp 2 l0 : EuclideanSpace ℝ (Fin 1)) := by
    intro h
    have hinj := WithLp.toLp_injective 2 (V := Fin 1 → ℝ)
    have heq : u0 = l0 := hinj h
    exact hlu_ne heq.symm
  have hdiff_ne : (WithLp.toLp 2 u0 : EuclideanSpace ℝ (Fin 1)) -ᵥ
      (WithLp.toLp 2 l0 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro h
    exact hab_ne ((vsub_eq_zero_iff_eq).mp h)
  have ha_mem_A : (WithLp.toLp 2 u0 : EuclideanSpace ℝ (Fin 1)) ∈
      affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹'
        fbaFeasible S0 l0 u0 0) :=
    mem_affineSpan ℝ ha_mem
  have hb_mem_A : (WithLp.toLp 2 l0 : EuclideanSpace ℝ (Fin 1)) ∈
      affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹'
        fbaFeasible S0 l0 u0 0) :=
    mem_affineSpan ℝ hb_mem
  have hdiff_mem : (WithLp.toLp 2 u0 : EuclideanSpace ℝ (Fin 1)) -ᵥ
      (WithLp.toLp 2 l0 : EuclideanSpace ℝ (Fin 1)) ∈
      (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹'
        fbaFeasible S0 l0 u0 0)).direction :=
    AffineSubspace.vsub_mem_direction ha_mem_A hb_mem_A
  have hnontriv : Nontrivial (affineSpan ℝ ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹' fbaFeasible S0 l0 u0 0)).direction := by
    have hvne : ((WithLp.toLp 2 u0 : EuclideanSpace ℝ (Fin 1)) -ᵥ
        (WithLp.toLp 2 l0 : EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin 1)) ≠ 0 := hdiff_ne
    have h0ne : (0 : (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin 1) →
        Fin 1 → ℝ) ⁻¹' fbaFeasible S0 l0 u0 0)).direction) ≠
        ⟨(WithLp.toLp 2 u0 : EuclideanSpace ℝ (Fin 1)) -ᵥ
          (WithLp.toLp 2 l0 : EuclideanSpace ℝ (Fin 1)), hdiff_mem⟩ := by
      intro h
      have hval := congrArg Subtype.val h
      simp at hval
      exact hvne hval.symm
    exact ⟨0, ⟨(WithLp.toLp 2 u0 : EuclideanSpace ℝ (Fin 1)) -ᵥ
      (WithLp.toLp 2 l0 : EuclideanSpace ℝ (Fin 1)), hdiff_mem⟩, h0ne⟩
  have hpos : 0 < Module.finrank ℝ (affineSpan ℝ ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹' fbaFeasible S0 l0 u0 0)).direction :=
    Module.finrank_pos
  have hle : Module.finrank ℝ (affineSpan ℝ ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹' fbaFeasible S0 l0 u0 0)).direction ≤ 1 := by
    have h1 := Submodule.finrank_le (affineSpan ℝ ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹' fbaFeasible S0 l0 u0 0)).direction
    have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
      rw [finrank_euclideanSpace]
      simp
    rw [h2] at h1
    exact h1
  exact le_antisymm hle hpos

private theorem boltzmannFluxDistribution_interval :
    ∃ (Z : ℝ → ℝ) (density : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      (∀ v ∈ (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹'
          fbaFeasible S0 l0 u0 0,
          density 0 v = 1 / (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 1) →
            Fin 1 → ℝ) ⁻¹' fbaFeasible S0 l0 u0 0)).toReal) ∧
      0 < Z 0 ∧ 0 < Z 1 ∧
      (∫ v in (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹'
          fbaFeasible S0 l0 u0 0, density 0 v ∂μHE[1]) = 1 ∧
      (∫ v in (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹'
          fbaFeasible S0 l0 u0 0, density 1 v ∂μHE[1]) = 1 ∧
      (∀ v ∈ (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹'
          fbaFeasible S0 l0 u0 0, 0 < density 0 v) ∧
        (∀ v ∈ (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) ⁻¹'
          fbaFeasible S0 l0 u0 0, 0 < density 1 v) := by
  obtain ⟨_, _, Z, density, _, _, _, h_uniform, h_beta⟩ :=
    Domains.Biology.BoltzmannFluxDistribution.exists_boltzmannFluxDistribution
      S0 l0 u0 xi0 hlu0 hP0 le_rfl hdim0
  obtain ⟨_, _, hZ0pos, _, hpos0, _, hInt0, _, _, _, _, _⟩ := h_beta 0 le_rfl
  obtain ⟨_, _, hZ1pos, _, hpos1, _, hInt1, _, _, _, _, _⟩ := h_beta 1 zero_le_one
  exact ⟨Z, density, h_uniform, hZ0pos, hZ1pos, hInt0, hInt1, hpos0, hpos1⟩

/-- Nonzero stoichiometric matrix coupling two reactions: the steady states satisfy
`v 0 = v 1`. -/
private def S1 : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]

/-- Lower flux bounds zero. -/
private def l1 : Fin 2 → ℝ := fun _ => 0

/-- Upper flux bounds one. -/
private def u1 : Fin 2 → ℝ := fun _ => 1

/-- Biomass coefficients one. -/
private def xi1 : Fin 2 → ℝ := fun _ => 1

private theorem hlu1 : l1 ≤ u1 := by
  intro i
  simp [l1, u1]

/-- The steady-state constraint for `S1` says the two fluxes agree. -/
private theorem mulVec_S1_eq_zero_iff {v : Fin 2 → ℝ} : S1 *ᵥ v = 0 ↔ v 0 = v 1 := by
  constructor
  · intro h
    have h0 := congrArg (fun f : Fin 1 → ℝ => f 0) h
    simp [S1, Matrix.mulVec] at h0
    have h1 : v 0 + -v 1 = 0 := h0
    linarith
  · intro h
    funext i
    fin_cases i
    simp [S1, Matrix.mulVec]
    have h1 : v 0 - v 1 = 0 := by rw [h, sub_self]
    exact h1

private theorem hP1 : (fbaFeasible S1 l1 u1 0).Nonempty := by
  refine ⟨0, Matrix.mulVec_zero _, ?_, ?_⟩
  · intro i
    simp [l1]
  · intro i
    simp [u1]

private theorem hdim1 : Module.finrank ℝ
    (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
      fbaFeasible S1 l1 u1 0)).direction = 1 := by
  have hu1mem : u1 ∈ fbaFeasible S1 l1 u1 0 := by
    refine ⟨by simp [mulVec_S1_eq_zero_iff, u1], hlu1, le_rfl⟩
  have hl1mem : l1 ∈ fbaFeasible S1 l1 u1 0 := by
    refine ⟨by simp [mulVec_S1_eq_zero_iff, l1], le_rfl, hlu1⟩
  have ha_mem : (WithLp.toLp 2 u1 : EuclideanSpace ℝ (Fin 2)) ∈
      (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        fbaFeasible S1 l1 u1 0 := by
    simpa using hu1mem
  have hb_mem : (WithLp.toLp 2 l1 : EuclideanSpace ℝ (Fin 2)) ∈
      (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        fbaFeasible S1 l1 u1 0 := by
    simpa using hl1mem
  have hu_ne : l1 ≠ u1 := by
    intro h
    have h0 : l1 0 ≠ u1 0 := by simp [l1, u1]
    exact h0 (congrArg (fun f => f 0) h)
  have hab_ne : (WithLp.toLp 2 u1 : EuclideanSpace ℝ (Fin 2)) ≠
      (WithLp.toLp 2 l1 : EuclideanSpace ℝ (Fin 2)) := by
    intro h
    have hinj := WithLp.toLp_injective 2 (V := Fin 2 → ℝ)
    have heq : u1 = l1 := hinj h
    exact hu_ne heq.symm
  have hdiff_ne : (WithLp.toLp 2 u1 : EuclideanSpace ℝ (Fin 2)) -ᵥ
      (WithLp.toLp 2 l1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    exact hab_ne ((vsub_eq_zero_iff_eq).mp h)
  have ha_mem_A : (WithLp.toLp 2 u1 : EuclideanSpace ℝ (Fin 2)) ∈
      affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        fbaFeasible S1 l1 u1 0) :=
    mem_affineSpan ℝ ha_mem
  have hb_mem_A : (WithLp.toLp 2 l1 : EuclideanSpace ℝ (Fin 2)) ∈
      affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        fbaFeasible S1 l1 u1 0) :=
    mem_affineSpan ℝ hb_mem
  have hdiff_mem : (WithLp.toLp 2 u1 : EuclideanSpace ℝ (Fin 2)) -ᵥ
      (WithLp.toLp 2 l1 : EuclideanSpace ℝ (Fin 2)) ∈
      (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        fbaFeasible S1 l1 u1 0)).direction :=
    AffineSubspace.vsub_mem_direction ha_mem_A hb_mem_A
  have hnontriv : Nontrivial (affineSpan ℝ ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).direction := by
    have hvne : ((WithLp.toLp 2 u1 : EuclideanSpace ℝ (Fin 2)) -ᵥ
        (WithLp.toLp 2 l1 : EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2)) ≠ 0 := hdiff_ne
    have h0ne : (0 : (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
        Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).direction) ≠
        ⟨(WithLp.toLp 2 u1 : EuclideanSpace ℝ (Fin 2)) -ᵥ
          (WithLp.toLp 2 l1 : EuclideanSpace ℝ (Fin 2)), hdiff_mem⟩ := by
      intro h
      have hval := congrArg Subtype.val h
      simp at hval
      exact hvne hval.symm
    exact ⟨0, ⟨(WithLp.toLp 2 u1 : EuclideanSpace ℝ (Fin 2)) -ᵥ
      (WithLp.toLp 2 l1 : EuclideanSpace ℝ (Fin 2)), hdiff_mem⟩, h0ne⟩
  have hpos : 0 < Module.finrank ℝ (affineSpan ℝ ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).direction :=
    Module.finrank_pos
  have hle : Module.finrank ℝ (affineSpan ℝ ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).direction ≤ 1 := by
    set φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
      ((LinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) -
        (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)) with hφ
    set ψ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 2 → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap with hψ
    have hφ_apply : ∀ x : Fin 2 → ℝ, φ x = x 0 - x 1 := fun x => by simp [hφ]
    have hψ_apply : ∀ p : EuclideanSpace ℝ (Fin 2), ψ p = WithLp.ofLp p := by
      intro p
      simp [hψ]
    have hcomp : ∀ p : EuclideanSpace ℝ (Fin 2), (φ.comp ψ) p = (ψ p) 0 - (ψ p) 1 := by
      intro p
      rw [LinearMap.comp_apply, hφ_apply]
    have hsub' : ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        fbaFeasible S1 l1 u1 0) ⊆ ↑(LinearMap.ker (φ.comp ψ)) := by
      intro p hp
      simp only [Set.mem_preimage, fbaFeasible, Set.mem_ofPred_eq] at hp
      obtain ⟨hSv, -, -⟩ := hp
      rw [mulVec_S1_eq_zero_iff] at hSv
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      calc (φ.comp ψ) p = (ψ p) 0 - (ψ p) 1 := hcomp p
        _ = WithLp.ofLp p 0 - WithLp.ofLp p 1 := by rw [hψ_apply]
        _ = 0 := by rw [hSv, sub_self]
    have haffine_le : affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
        Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0) ≤ ↑(LinearMap.ker (φ.comp ψ)) := by
      rw [affineSpan_le]
      simpa [Submodule.coe_toAffineSubspace] using hsub'
    have hdir_le : (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
        Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).direction ≤
        LinearMap.ker (φ.comp ψ) := by
      have h := AffineSubspace.direction_le haffine_le
      rwa [Submodule.toAffineSubspace_direction] at h
    have hψ_eq : ψ = ⇑(WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)) := by
      simp only [hψ, LinearEquiv.coe_toLinearMap]
    have hψ_surj : Function.Surjective ψ := by
      rw [hψ_eq]
      exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).bijective.2
    have hφ_surj : Function.Surjective φ := by
      intro y
      refine ⟨y • ![1, 0], by simp [hφ]⟩
    have hsurj : Function.Surjective (φ.comp ψ) := by
      have hcomp_eq : ⇑(φ.comp ψ) = ⇑φ ∘ ⇑ψ := LinearMap.coe_comp _ _
      rw [hcomp_eq]
      exact hφ_surj.comp hψ_surj
    have hrange : (φ.comp ψ).range = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hfin2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      rw [finrank_euclideanSpace]
      simp
    have hfin1 : Module.finrank ℝ ↥(⊤ : Submodule ℝ ℝ) = 1 :=
      (Submodule.topEquiv.finrank_eq).trans (Module.finrank_self ℝ)
    have hrn := LinearMap.finrank_range_add_finrank_ker (φ.comp ψ)
    rw [hrange, hfin2, hfin1] at hrn
    have hker1 : Module.finrank ℝ ↥(LinearMap.ker (φ.comp ψ)) = 1 := by omega
    calc Module.finrank ℝ (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
        Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).direction
        ≤ Module.finrank ℝ ↥(LinearMap.ker (φ.comp ψ)) := Submodule.finrank_mono hdir_le
      _ = 1 := hker1
  exact le_antisymm hle hpos

private theorem boltzmannFluxDistribution_diagonal :
    ∃ (Z : ℝ → ℝ) (density : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (meanGrowth entropy informationCost : ℝ → ℝ),
      (∀ v ∈ (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
          fbaFeasible S1 l1 u1 0,
          density 0 v = 1 / (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
            Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).toReal) ∧
      Z 0 = (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
          fbaFeasible S1 l1 u1 0)).toReal ∧
      0 < Z 1 ∧
      (∫ v in (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
          fbaFeasible S1 l1 u1 0, density 1 v ∂μHE[1]) = 1 ∧
      (∀ v ∈ (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
          fbaFeasible S1 l1 u1 0, 0 < density 1 v) ∧
      informationCost 0 = 0 ∧
      meanGrowth 0 = (∫ v in (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
          fbaFeasible S1 l1 u1 0, (∑ i, xi1 i * v i) ∂μHE[1]) /
        (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
          fbaFeasible S1 l1 u1 0)).toReal ∧
      entropy 0 = Real.logb 2 (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
        Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).toReal := by
  obtain ⟨hμpos, hμfin, Z, density, meanGrowth, entropy, informationCost,
      h_uniform, h_beta⟩ :=
    Domains.Biology.BoltzmannFluxDistribution.exists_boltzmannFluxDistribution
      S1 l1 u1 xi1 hlu1 hP1 le_rfl hdim1
  obtain ⟨_, _, hZ0pos, hdens0, _, _, _, _, hmean0eq, _, hent0eq, hinfo0eq⟩ :=
    h_beta 0 le_rfl
  obtain ⟨_, _, hZ1pos, _, hpos1, _, hInt1, _, _, _, _, _⟩ :=
    h_beta 1 zero_le_one
  have hmeas : MeasurableSet ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
      Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0) := by
    have hcl : IsClosed (fbaFeasible S1 l1 u1 0) := by
      refine IsClosed.inter (isClosed_eq ?_ continuous_const)
        (IsClosed.inter (isClosed_le continuous_const continuous_id)
          (isClosed_le continuous_id continuous_const))
      exact Continuous.matrix_mulVec continuous_const continuous_id
    have hcont : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
        Fin 2 → ℝ) := by
      have h := LinearMap.continuous_of_finiteDimensional
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap
      have heq : (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) =
          ⇑(WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap := by
        funext p
        simp
      rw [heq]
      exact h
    exact (IsClosed.preimage hcont hcl).measurableSet
  have hvol_ne : (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
      fbaFeasible S1 l1 u1 0)).toReal ≠ 0 := by
    have hpos : 0 < (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        fbaFeasible S1 l1 u1 0)).toReal :=
      ENNReal.toReal_pos (ne_of_gt hμpos) (ne_of_lt hμfin)
    exact ne_of_gt hpos
  have hZ0 : Z 0 = (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
      fbaFeasible S1 l1 u1 0)).toReal := by
    obtain ⟨w, hw⟩ := hP1
    have hw' : (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 2)) ∈
        (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
          fbaFeasible S1 l1 u1 0 := by
      simpa using hw
    have h1 := hdens0 _ hw'
    have h2 := h_uniform _ hw'
    rw [zero_mul, Real.exp_zero] at h1
    rw [h1] at h2
    have hZne : Z 0 ≠ 0 := ne_of_gt hZ0pos
    rw [div_eq_div_iff hZne hvol_ne] at h2
    linarith
  have hinfo0' : informationCost 0 = 0 := by
    rw [hinfo0eq]
    exact sub_self _
  have hmean0eq' : meanGrowth 0 = ∫ v in (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
      Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0,
      (∑ i, xi1 i * v i) * density 0 v ∂μHE[1] := hmean0eq
  have hmean0' : meanGrowth 0 = (∫ v in (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
      Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0, (∑ i, xi1 i * v i) ∂μHE[1]) /
      (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        fbaFeasible S1 l1 u1 0)).toReal := by
    have hcongr : ∀ᵐ v ∂μHE[1], v ∈ (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
        Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0 →
        (∑ i, xi1 i * v i) * density 0 v =
          (∑ i, xi1 i * v i) * (1 / (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
            Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).toReal) := by
      exact Filter.Eventually.of_forall (fun v hv => by rw [h_uniform v hv])
    rw [hmean0eq', setIntegral_congr_ae hmeas hcongr, integral_mul_const]
    exact (div_eq_mul_one_div _ _).symm
  have hent0eq' : entropy 0 = -(∫ v in (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
      Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0,
      density 0 v * Real.logb 2 (density 0 v) ∂μHE[1]) := hent0eq
  have hent0' : entropy 0 = Real.logb 2 (μHE[1] ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
      fbaFeasible S1 l1 u1 0)).toReal := by
    have hcongrE : ∀ᵐ v ∂μHE[1], v ∈ (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
        Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0 →
        density 0 v * Real.logb 2 (density 0 v) =
          (1 / (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
            fbaFeasible S1 l1 u1 0)).toReal) *
            Real.logb 2 (1 / (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
              Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).toReal) := by
      exact Filter.Eventually.of_forall (fun v hv => by rw [h_uniform v hv])
    rw [hent0eq', setIntegral_congr_ae hmeas hcongrE, setIntegral_const, smul_eq_mul]
    show -( (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        fbaFeasible S1 l1 u1 0)).toReal *
      ((1 / (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        fbaFeasible S1 l1 u1 0)).toReal) *
        Real.logb 2 (1 / (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
          Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).toReal))) =
      Real.logb 2 (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        fbaFeasible S1 l1 u1 0)).toReal
    have hL : Real.logb 2 (1 / (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
        Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).toReal) =
        -Real.logb 2 (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
          fbaFeasible S1 l1 u1 0)).toReal := by
      have hdiv := Real.logb_div (b := (2 : ℝ)) (x := (1 : ℝ))
        (y := (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
          fbaFeasible S1 l1 u1 0)).toReal) one_ne_zero hvol_ne
      rw [Real.logb_one, zero_sub] at hdiv
      exact hdiv
    have hmul : (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        fbaFeasible S1 l1 u1 0)).toReal *
        ((1 / (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
          fbaFeasible S1 l1 u1 0)).toReal) *
          -Real.logb 2 (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
            Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).toReal) =
        -Real.logb 2 (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
          fbaFeasible S1 l1 u1 0)).toReal := by
      calc (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
          fbaFeasible S1 l1 u1 0)).toReal *
          ((1 / (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
            fbaFeasible S1 l1 u1 0)).toReal) *
            -Real.logb 2 (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
              Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).toReal)
          = ((μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
            fbaFeasible S1 l1 u1 0)).toReal *
            (1 / (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
              fbaFeasible S1 l1 u1 0)).toReal)) *
            -Real.logb 2 (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
              Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).toReal := by ring
        _ = 1 * -Real.logb 2 (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
            Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).toReal := by
            rw [mul_one_div_cancel hvol_ne]
        _ = -Real.logb 2 (μHE[1] ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) →
            Fin 2 → ℝ) ⁻¹' fbaFeasible S1 l1 u1 0)).toReal := one_mul _
    rw [hL, hmul, neg_neg]
  exact ⟨Z, density, meanGrowth, entropy, informationCost, h_uniform, hZ0, hZ1pos,
    hInt1, hpos1, hinfo0', hmean0', hent0'⟩

end DomainsTest.Biology.BoltzmannFluxDistribution
