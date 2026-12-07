/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.RegularGraphonMinimizesReproduction

/-!
# Tests for regular graphons minimizing the reproduction number

On the one-point Dirac space, the constant graphon `W ≡ 1/2` with
`β = 2`, `θ = 3`, `γ = 5` has constant degree `1/2` and mean `1/2`, so the
theorem gives `R₀ = 2 * 3 * (1/2) / 5 = 3/5`, checked against the independent
computation for the scalar operator `(3/5) • 1`. The constant graphon
`W ≡ 3/4` has mean `3/4`, strictly above `p = 1/2`, so the lower-bound half
gives `3/5 ≤ R₀`, while the independent computation gives `R₀ = 9/10`,
strictly above the bound; the regular graphon attains the minimum.
-/

open Filter MeasureTheory
open WantedExt.Biology.Epidemiology.RegularGraphonMinimizesReproductionWanted

namespace DomainsTest.Biology.Epidemiology.RegularGraphonMinimizesReproduction

private abbrev Point := PUnit.{1}

local notation "μ₁" => Measure.dirac (PUnit.unit : Point)

local notation "E" => Lp ℝ 2 μ₁

private theorem mem_half : ((1/2 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [Set.mem_Icc]

private theorem mem_three_quarter : ((3/4 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [Set.mem_Icc]

private theorem graphon_const (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    IsGraphon (fun _ _ : Point => c) :=
  ⟨measurable_const, fun _ _ => rfl, fun _ _ => hc⟩

private theorem deg_const (c : ℝ) (x : Point) :
    graphonDegree μ₁ (fun _ _ : Point => c) x = c := by
  simp only [graphonDegree, integral_dirac]

private theorem mean_const (c : ℝ) :
    meanDegree μ₁ (fun _ _ : Point => c) = c := by
  have e : (∫ x, graphonDegree μ₁ (fun _ _ : Point => c) x ∂μ₁)
      = ∫ _ : Point, c ∂μ₁ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => deg_const c x)
  calc meanDegree μ₁ (fun _ _ : Point => c)
      = ∫ x, graphonDegree μ₁ (fun _ _ : Point => c) x ∂μ₁ := rfl
    _ = ∫ _ : Point, c ∂μ₁ := e
    _ = c := integral_dirac _ _

private theorem action_const (c K0 : ℝ) (φ : E)
    (hK0 : ∀ x : Point, K0 * φ x = (2 * 3 / 5) * (c * φ x)) :
    ((((K0 : ℝ) • (1 : E →L[ℝ] E)) φ : E) : Point → ℝ) =ᵐ[μ₁]
      fun x => (2 * 3 / 5) * ∫ y, (fun _ _ : Point => c) x y * φ y ∂μ₁ := by
  have h := Lp.coeFn_smul K0 φ
  rw [ae_dirac_eq] at h ⊢
  simp only [Filter.EventuallyEq, Filter.eventually_pure, smul_apply,
    one_apply_eq_self, Pi.smul_apply, smul_eq_mul, integral_dirac] at h ⊢
  rw [h]
  exact hK0 _

local notation "Khalf" => ((3/5 : ℝ) • (1 : E →L[ℝ] E))

private theorem hK_half : ∀ φ : E,
    (((Khalf) φ : E) : Point → ℝ) =ᵐ[μ₁]
      fun x => (2 * 3 / 5) * ∫ y, (fun _ _ : Point => (1/2 : ℝ)) x y * φ y ∂μ₁ :=
  fun φ => action_const (1/2) (3/5) φ (fun _ => by ring)

private theorem hmain_half :
    (meanDegree μ₁ (fun _ _ : Point => (1/2 : ℝ)) ≥ 1/2 →
      2 * 3 * (1/2) / 5 ≤ gelfandRadius Khalf) ∧
    ((∀ x, graphonDegree μ₁ (fun _ _ : Point => (1/2 : ℝ)) x = 1/2) →
      gelfandRadius Khalf = 2 * 3 * (1/2) / 5) :=
  minimizes_R0_of_constantDegree (μ := μ₁)
    (fun _ _ : Point => (1/2 : ℝ)) 2 3 5 (1/2) (by norm_num) (by norm_num)
    (by norm_num) mem_half (graphon_const (1/2) mem_half) Khalf hK_half

private theorem onePoint_nontrivial : Nontrivial E := by
  let h : MemLp (fun _ : Point => (1 : ℝ)) 2 μ₁ := memLp_const 1
  refine ⟨⟨h.toLp _, 0, ?_⟩⟩
  intro heq
  have he : (fun _ : Point => (1 : ℝ)) =ᵐ[μ₁] 0 :=
    h.coeFn_toLp.symm.trans (heq ▸ Lp.coeFn_zero ℝ 2 μ₁)
  simp [ae_dirac_eq, Filter.EventuallyEq, Filter.eventually_pure] at he

example : gelfandRadius Khalf = 3/5 := by
  have hval : gelfandRadius Khalf = 2 * 3 * (1/2) / 5 :=
    hmain_half.2 (fun x => deg_const (1/2) x)
  rw [hval]
  norm_num

example : gelfandRadius Khalf = 3/5 := by
  let : Nontrivial E := onePoint_nontrivial
  rw [gelfandRadius_smul, gelfandRadius_one]
  norm_num

local notation "Kthree" => ((9/10 : ℝ) • (1 : E →L[ℝ] E))

private theorem hK_three : ∀ φ : E,
    (((Kthree) φ : E) : Point → ℝ) =ᵐ[μ₁]
      fun x => (2 * 3 / 5) * ∫ y, (fun _ _ : Point => (3/4 : ℝ)) x y * φ y ∂μ₁ :=
  fun φ => action_const (3/4) (9/10) φ (fun _ => by ring)

private theorem hmain_three :
    (meanDegree μ₁ (fun _ _ : Point => (3/4 : ℝ)) ≥ 1/2 →
      2 * 3 * (1/2) / 5 ≤ gelfandRadius Kthree) ∧
    ((∀ x, graphonDegree μ₁ (fun _ _ : Point => (3/4 : ℝ)) x = 1/2) →
      gelfandRadius Kthree = 2 * 3 * (1/2) / 5) :=
  minimizes_R0_of_constantDegree (μ := μ₁)
    (fun _ _ : Point => (3/4 : ℝ)) 2 3 5 (1/2) (by norm_num) (by norm_num)
    (by norm_num) mem_half (graphon_const (3/4) mem_three_quarter) Kthree hK_three

private theorem hmean_three : meanDegree μ₁ (fun _ _ : Point => (3/4 : ℝ)) ≥ 1/2 := by
  rw [mean_const]
  norm_num

example : (3/5 : ℝ) ≤ gelfandRadius Kthree := by
  calc (3/5 : ℝ) = 2 * 3 * (1/2) / 5 := by norm_num
    _ ≤ gelfandRadius Kthree := hmain_three.1 hmean_three

example : (3/5 : ℝ) < gelfandRadius Kthree := by
  have hrad : gelfandRadius Kthree = 9/10 := by
    let : Nontrivial E := onePoint_nontrivial
    rw [gelfandRadius_smul, gelfandRadius_one]
    norm_num
  rw [hrad]
  norm_num

end DomainsTest.Biology.Epidemiology.RegularGraphonMinimizesReproduction
