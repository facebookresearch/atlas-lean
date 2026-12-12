/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ConstantRelativeMutability

/-! Tests for the constant relative mutability test. With the identity correction and rates in
ratio $2$, the predicted distance between the strains is the strains' own distance; the rejection
threshold vanishes at level $2$; the expected distance of the witness follows from the gene's on a
one-point time; and the test with expected distances has level $1/20$ at threshold
$\sqrt{\ln 40/(2n)}$. -/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.ConstantRelativeMutability

open Domains.Biology.ComputationalBiology.ConstantRelativeMutability MeasureTheory
  ProbabilityTheory

/-- With the identity correction and reference distances $1/2$ and $1/4$ (ratio $2$), the
prediction from a witness distance $1/4$ between the strains is $1/2$. -/
example : id (1 / 2 : ℝ) / id (1 / 4) * id (1 / 4) = 1 / 2 := by
  norm_num

/-- At level $\delta_r = 2$ the rejection threshold is $0$. -/
example (n : ℕ) : √(Real.log (2 / 2) / (2 * n)) = 0 := by
  simp

/-- On a one-point time with rates $1/2$ and $1/4$ (ratio $2$) and the identity correction, the
expected distance of the witness is $\mathrm{corr}(1/2)/2$. -/
example :
    ∫ _t, (fun _ : Unit => (1 / 4 : ℝ)) _t ∂(Measure.dirac ()) = id (1 / 2 : ℝ) / 2 := by
  have h := hoeffding_crm_test (μ := Measure.dirac ()) id id (fun _ _ => rfl)
    (fun _ : Unit => (1 / 2 : ℝ)) (fun _ => 1 / 4) 2 (fun _ => by norm_num)
    (Measure.dirac ()) (Measure.dirac ()) (1 / 2) (1 / 4) (1 / 2) (1 / 4)
    (by simp) (by simp) (by simp) (by simp) (by norm_num) (by norm_num)
    (fun (_ : Fin 1) (_ : Unit) => (1 / 2 : ℝ)) (iIndepFun.of_subsingleton)
    (fun _ => aemeasurable_const) (fun _ => Filter.Eventually.of_forall fun _ => by norm_num)
    (fun _ => by simp)
  exact h.1 (by norm_num) (Measure.dirac ()) (1 / 2) (by simp)

/-- The test with expected distances has level $1/20$: the deviation exceeds the threshold at
$\delta_r = 1/20$ with probability at most $1/20$. -/
example {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (corr corrInv : ℝ → ℝ)
    (hinv : ∀ h ∈ Set.Icc (0 : ℝ) 1, corrInv (corr h) = h) (rg rw : T → ℝ) (ρ : ℝ)
    (hcrm : ∀ t, rg t = ρ * rw t) (νR νS : Measure T) (hgR hwR hgS hwS : ℝ)
    (hgR_eq : corr hgR = ∫ t, rg t ∂νR) (hwR_eq : corr hwR = ∫ t, rw t ∂νR)
    (hgS_eq : corr hgS = ∫ t, rg t ∂νS) (hwS_eq : corr hwS = ∫ t, rw t ∂νS)
    (hgS_mem : hgS ∈ Set.Icc (0 : ℝ) 1) (hwR_ne : corr hwR ≠ 0) {n : ℕ} (hn : 0 < n)
    (D : Fin n → Ω → ℝ) (hind : iIndepFun D μ) (hmeas : ∀ i, AEMeasurable (D i) μ)
    (hD : ∀ i, ∀ᵐ ω ∂μ, D i ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i, μ[D i] = hgS) :
    μ.real {ω | √(Real.log (2 / (1 / 20)) / (2 * n)) <
      |(1 / n : ℝ) * ∑ i, D i ω - corrInv (corr hgR / corr hwR * corr hwS)|} ≤ 1 / 20 :=
  (hoeffding_crm_test corr corrInv hinv rg rw ρ hcrm νR νS hgR hwR hgS hwS hgR_eq hwR_eq hgS_eq
    hwS_eq hgS_mem hwR_ne D hind hmeas hD hmean).2.2.2 (1 / 20) (by norm_num) hn

end DomainsTest.Biology.ComputationalBiology.ConstantRelativeMutability
