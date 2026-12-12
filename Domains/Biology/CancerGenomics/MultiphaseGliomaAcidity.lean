/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import MathlibExt.Analysis.PDE.PoissonDirichlet

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Multiphase glioma–acidity cross-diffusion model

Brain tissue near a glioma is modelled as a saturated mixture of glioma cells (volume fraction
`u_c`), normal tissue (`u_m`) and necrotic matter (`u_n = 1 - u_c - u_m`), with proton
concentration `h`. Mass and momentum balances with interphase drag give a reaction–cross-diffusion
system for `(u_c, u_m, h)`: the fluxes of `u_c` and `u_m` combine `∇(u_c τ_c)` and `∇(u_m τ_m)`,
where `τ_c = α_c u_c + g(h)`, `g(h) = χ h / (1 + h / h_max)` and `τ_m = α_m (1 + θ u_c) u_m`, plus
transport along a given total flux `J_sum`, while `h` diffuses with coefficient `D_h`.

This module defines the parameters, the coefficient functions, the reduced drag matrix and a
closed-form inverse, the positivity conditions on the pressure parameters, the reaction-term
hypotheses, admissible total fluxes and initial data, and weak solutions of the no-flux problem.
It proves that the closed state set is the closure of the open one, that the closed-form matrix
inverts the drag matrix, the factorized form, signs and bounds of the mobility coefficients, the
chain-rule form of the pressure gradients, and the positivity of the determinant `d_P` on the
closed simplex under the positivity conditions.

## Main definitions

* `Params`, `Params.Ordered`: the model constants and the ordering `K_cm ≤ K_cn ≤ K_mn`.
* `Params.aCC`, `Params.aCM`, `Params.aMC`, `Params.aMM`: the mobility coefficients.
* `Params.PositivityConditions`: the two quartic positivity conditions.
* `ReactionHypotheses`, `TotalFluxAdmissible`, `IsInitialDatum`: the data of the problem.
* `IsWeakSolution`: global weak solutions on `[0, ∞) × Ω` with no-flux boundary conditions.
* `IsDualWeakSolution`: weak solutions whose time derivatives lie in `L²_loc((H¹)′)` and whose
  initial data are taken in `L²(Ω)`.

## Main results

* `closure_openState`, `Params.dragMatrix_inv`, `Params.mobility_factorization`,
  `Params.mobility_signs`, `Params.detPtilde_pos`.

## References

* P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
  acidosis*, arXiv:2106.15241 (2021), §3.1, §3.3 and §4.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.MultiphaseGliomaAcidity

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)

/-- **Parameters of the multiphase glioma–acidity model.** The drag coefficients `K_cm`, `K_cn`,
`K_mn` between glioma cells (`c`), normal tissue (`m`) and necrotic matter (`n`), the pressure
coefficients `α_c`, `α_m`, the compression factor `θ`, the acidity saturation level `h_max`, the
pH-taxis strength `χ` and the proton diffusion coefficient `D_h`, all positive.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), §3.1 (assumptions on `K` and `D_h`, equations (3.3)–(3.4)). -/
structure Params where
  -- drag coefficients
  Kcm : ℝ
  Kcn : ℝ
  Kmn : ℝ
  -- pressure coefficients
  αc : ℝ
  αm : ℝ
  θ : ℝ
  -- acidity pressure
  hmax : ℝ
  χ : ℝ
  -- proton diffusion
  Dh : ℝ
  Kcm_pos : 0 < Kcm
  Kcn_pos : 0 < Kcn
  Kmn_pos : 0 < Kmn
  αc_pos : 0 < αc
  αm_pos : 0 < αm
  θ_pos : 0 < θ
  hmax_pos : 0 < hmax
  χ_pos : 0 < χ
  Dh_pos : 0 < Dh

namespace Params

variable (p : Params)

/-- **Ordering of the drag coefficients.** The drag coefficients satisfy `K_cm ≤ K_cn ≤ K_mn`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.53). -/
def Ordered : Prop := p.Kcm ≤ p.Kcn ∧ p.Kcn ≤ p.Kmn

/-- **Saturating acidity pressure.** `g(h) = χ h / (1 + h / h_max)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.3). -/
noncomputable def g (h : ℝ) : ℝ := p.χ * h / (1 + h / p.hmax)

/-- **Derivative of the acidity pressure.** `g'(h) = χ / (1 + h / h_max)²`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.3). -/
noncomputable def gDeriv (h : ℝ) : ℝ := p.χ / (1 + h / p.hmax) ^ 2

/-- **Differentiability of the acidity pressure.** If `1 + h / h_max ≠ 0`, then `g` has
derivative `gDeriv h = χ / (1 + h / h_max)²` at `h`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.3). -/
theorem hasDerivAt_g {h : ℝ} (hh : 1 + h / p.hmax ≠ 0) : HasDerivAt p.g (p.gDeriv h) h := by
  have hd : HasDerivAt (fun x : ℝ => 1 + x / p.hmax) (1 / p.hmax) h :=
    ((hasDerivAt_id' h).div_const p.hmax).const_add 1
  have hn : HasDerivAt (fun x : ℝ => p.χ * x) p.χ h := by
    simpa using (hasDerivAt_id' h).const_mul p.χ
  have hq := hn.div hd hh
  have hm := p.hmax_pos.ne'
  unfold g gDeriv
  convert hq using 1
  field_simp
  ring

/-- **Glioma extra pressure.** `τ_c(u_c, h) = α_c u_c + g(h)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.3). -/
noncomputable def tauC (uc h : ℝ) : ℝ := p.αc * uc + p.g h

/-- **Normal-tissue extra pressure.** `τ_m(u_c, u_m) = α_m (1 + θ u_c) u_m`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.4). -/
noncomputable def tauM (uc um : ℝ) : ℝ := p.αm * (1 + p.θ * uc) * um

/-- **Chain-rule gradient of the glioma pressure product.** For values `u_c`, `h` and gradient
components `du_c`, `dh`, the expression `(2 α_c u_c + g(h)) du_c + u_c g'(h) dh`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.3) and eq. (3.51a). -/
noncomputable def gradPressureC (uc h duc dh : ℝ) : ℝ :=
  (2 * p.αc * uc + p.g h) * duc + uc * p.gDeriv h * dh

/-- **Chain-rule gradient of the tissue pressure product.** For values `u_c`, `u_m` and gradient
components `du_c`, `du_m`, the expression `θ α_m u_m² du_c + 2 α_m (1 + θ u_c) u_m du_m`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.60). -/
noncomputable def gradPressureM (uc um duc dum : ℝ) : ℝ :=
  p.θ * p.αm * um ^ 2 * duc + 2 * p.αm * (1 + p.θ * uc) * um * dum

/-- **Derivative of the glioma pressure product along a curve.** If `u` and `w` have derivatives
`u'` and `w'` at `s` and `1 + w(s) / h_max ≠ 0`, then `r ↦ u(r) τ_c(u(r), w(r))` has derivative
`gradPressureC (u s) (w s) u' w'` at `s`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.3). -/
theorem hasDerivAt_mul_tauC {u w : ℝ → ℝ} {u' w' s : ℝ} (hu : HasDerivAt u u' s)
    (hw : HasDerivAt w w' s) (hden : 1 + w s / p.hmax ≠ 0) :
    HasDerivAt (fun r => u r * p.tauC (u r) (w r)) (p.gradPressureC (u s) (w s) u' w') s := by
  have hg : HasDerivAt (fun r => p.g (w r)) (p.gDeriv (w s) * w') s :=
    HasDerivAt.comp s (p.hasDerivAt_g hden) hw
  have hm := HasDerivAt.fun_mul hu (HasDerivAt.fun_add (HasDerivAt.const_mul p.αc hu) hg)
  unfold tauC gradPressureC
  convert hm using 1
  ring

/-- **Derivative of the tissue pressure product along a curve.** If `u` and `v` have derivatives
`u'` and `v'` at `s`, then `r ↦ v(r) τ_m(u(r), v(r))` has derivative
`gradPressureM (u s) (v s) u' v'` at `s`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.60). -/
theorem hasDerivAt_mul_tauM {u v : ℝ → ℝ} {u' v' s : ℝ} (hu : HasDerivAt u u' s)
    (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r => v r * p.tauM (u r) (v r)) (p.gradPressureM (u s) (v s) u' v') s := by
  have ht := HasDerivAt.fun_mul (HasDerivAt.const_mul p.αm
    (HasDerivAt.const_add 1 (HasDerivAt.const_mul p.θ hu))) hv
  have hm := HasDerivAt.fun_mul hv ht
  unfold tauM gradPressureM
  convert hm using 1
  ring

/-- **Relative excess drag of glioma cells on necrotic matter.** `ε_c = K_cn / K_cm - 1`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.55). -/
noncomputable def epsC : ℝ := p.Kcn / p.Kcm - 1

/-- **Relative excess drag of tissue on necrotic matter.** `ε_m = K_mn / K_cm - 1`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.55). -/
noncomputable def epsM : ℝ := p.Kmn / p.Kcm - 1

/-- **Order of the excess drags.** If `K_cm ≤ K_cn ≤ K_mn`, then `0 ≤ ε_c ≤ ε_m`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), §3.3, display (3.58). -/
theorem eps_bounds (hK : p.Ordered) : 0 ≤ p.epsC ∧ p.epsC ≤ p.epsM := by
  have h0 := p.Kcm_pos
  refine ⟨sub_nonneg.2 ((one_le_div h0).2 hK.1), ?_⟩
  unfold epsC epsM
  gcongr
  exact hK.2

/-- **Drag normalizer `S₁`.** With `u_n = 1 - u_c - u_m`,
`S₁ = (K_cm K_cn u_c + K_cm K_mn u_m + K_cn K_mn u_n) / K_cm²`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.36). -/
noncomputable def S1 (uc um : ℝ) : ℝ :=
  (p.Kcm * p.Kcn * uc + p.Kcm * p.Kmn * um + p.Kcn * p.Kmn * (1 - uc - um)) / p.Kcm ^ 2

/-- **Mobility factor `S₂`.** `S₂ = 1 + ε_c (1 - u_m) + ε_m (1 - u_c)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.57). -/
noncomputable def S2 (uc um : ℝ) : ℝ := 1 + p.epsC * (1 - um) + p.epsM * (1 - uc)

/-- **`S₁` in terms of the excess drags.** For all `u_c`, `u_m`,
`S₁ = (1 + ε_c) u_c + (1 + ε_m) u_m + (1 + ε_c)(1 + ε_m)(1 - u_c - u_m)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.56). -/
theorem S1_eq (uc um : ℝ) :
    p.S1 uc um = (1 + p.epsC) * uc + (1 + p.epsM) * um +
      (1 + p.epsC) * (1 + p.epsM) * (1 - uc - um) := by
  have h0 := p.Kcm_pos.ne'
  unfold S1 epsC epsM
  field_simp
  ring

/-- **Positivity of `S₁` on the closed simplex.** If `u_c, u_m ≥ 0` and `u_c + u_m ≤ 1`, then
`S₁(u_c, u_m) > 0`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.36). -/
theorem S1_pos {uc um : ℝ} (huc : 0 ≤ uc) (hum : 0 ≤ um) (hsum : uc + um ≤ 1) :
    0 < p.S1 uc um := by
  have h1 := mul_pos p.Kcm_pos p.Kcn_pos
  have h2 := mul_pos p.Kcm_pos p.Kmn_pos
  have h3 := mul_pos p.Kcn_pos p.Kmn_pos
  have hun : 0 ≤ 1 - uc - um := by linarith
  have hn : 0 < p.Kcm * p.Kcn * uc + p.Kcm * p.Kmn * um + p.Kcn * p.Kmn * (1 - uc - um) := by
    rcases eq_or_lt_of_le huc with hc | hc
    · rcases eq_or_lt_of_le hum with hm | hm
      · subst hc hm
        nlinarith
      · nlinarith [mul_pos h2 hm, mul_nonneg h3.le hun]
    · nlinarith [mul_pos h1 hc, mul_nonneg h2.le hum, mul_nonneg h3.le hun]
  unfold S1
  exact div_pos hn (by have := p.Kcm_pos; positivity)

/-- **Bounds on `S₁`.** If `K_cm ≤ K_cn ≤ K_mn`, `u_c, u_m ≥ 0` and `u_c + u_m ≤ 1`, then
`1 + ε_c ≤ S₁(u_c, u_m) ≤ (1 + ε_c)(1 + ε_m)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.58). -/
theorem S1_bounds (hK : p.Ordered) {uc um : ℝ} (huc : 0 ≤ uc) (hum : 0 ≤ um)
    (hsum : uc + um ≤ 1) :
    1 + p.epsC ≤ p.S1 uc um ∧ p.S1 uc um ≤ (1 + p.epsC) * (1 + p.epsM) := by
  obtain ⟨ha, hab⟩ := p.eps_bounds hK
  have hb : 0 ≤ p.epsM := ha.trans hab
  have hun : 0 ≤ 1 - uc - um := by linarith
  rw [S1_eq]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hab) hum,
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + p.epsC) hb) hun]
  · nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + p.epsC) hb) huc,
      mul_nonneg (mul_nonneg ha (by linarith : 0 ≤ 1 + p.epsM)) hum]

/-- **Bounds on `S₂`.** If `K_cm ≤ K_cn ≤ K_mn`, `u_c, u_m ≥ 0` and `u_c + u_m ≤ 1`, then
`1 + ε_c ≤ S₂(u_c, u_m) ≤ 1 + ε_c + ε_m`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.59). -/
theorem S2_bounds (hK : p.Ordered) {uc um : ℝ} (huc : 0 ≤ uc) (hum : 0 ≤ um)
    (hsum : uc + um ≤ 1) :
    1 + p.epsC ≤ p.S2 uc um ∧ p.S2 uc um ≤ 1 + p.epsC + p.epsM := by
  obtain ⟨ha, hab⟩ := p.eps_bounds hK
  have hb : 0 ≤ p.epsM := ha.trans hab
  unfold S2
  constructor
  · nlinarith [mul_nonneg hb (by linarith : 0 ≤ 1 - uc - um), mul_nonneg (sub_nonneg.2 hab) hum]
  · nlinarith [mul_nonneg ha hum, mul_nonneg hb huc]

/-- **Mobility numerator `D_cc`.** `D_cc = (K_cm u_c + K_mn (1 - u_c))(1 - u_c) +
(K_cn - K_cm) u_c u_m`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.45). -/
def Dcc (uc um : ℝ) : ℝ :=
  (p.Kcm * uc + p.Kmn * (1 - uc)) * (1 - uc) + (p.Kcn - p.Kcm) * uc * um

/-- **Mobility numerator `D_cm`.** `D_cm = -(K_cm u_c + K_mn (1 - u_c)) u_c -
(K_cn - K_cm) u_c (1 - u_m)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.46). -/
def Dcm (uc um : ℝ) : ℝ :=
  -(p.Kcm * uc + p.Kmn * (1 - uc)) * uc - (p.Kcn - p.Kcm) * uc * (1 - um)

/-- **Mobility numerator `D_mc`.** `D_mc = -(K_cm u_m + K_cn (1 - u_m)) u_m -
(K_mn - K_cm) u_m (1 - u_c)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.47). -/
def Dmc (uc um : ℝ) : ℝ :=
  -(p.Kcm * um + p.Kcn * (1 - um)) * um - (p.Kmn - p.Kcm) * um * (1 - uc)

/-- **Mobility numerator `D_mm`.** `D_mm = (K_cm u_m + K_cn (1 - u_m))(1 - u_m) +
(K_mn - K_cm) u_c u_m`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.48). -/
def Dmm (uc um : ℝ) : ℝ :=
  (p.Kcm * um + p.Kcn * (1 - um)) * (1 - um) + (p.Kmn - p.Kcm) * uc * um

/-- **Factorized mobility numerators.** For all `u_c`, `u_m`, with `u_n = 1 - u_c - u_m`:
`D_cc = K_cm (S₂ (1 - u_c) - u_n ε_c)`, `D_cm = -K_cm S₂ u_c`, `D_mc = -K_cm S₂ u_m` and
`D_mm = K_cm (S₂ (1 - u_m) - u_n ε_m)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.54). -/
theorem D_factorization (uc um : ℝ) :
    p.Dcc uc um = p.Kcm * (p.S2 uc um * (1 - uc) - (1 - uc - um) * p.epsC) ∧
      p.Dcm uc um = -(p.Kcm * p.S2 uc um * uc) ∧
      p.Dmc uc um = -(p.Kcm * p.S2 uc um * um) ∧
      p.Dmm uc um = p.Kcm * (p.S2 uc um * (1 - um) - (1 - uc - um) * p.epsM) := by
  have h0 := p.Kcm_pos.ne'
  unfold Dcc Dcm Dmc Dmm S2 epsC epsM
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Column sums of the mobility numerators.** For all `u_c`, `u_m`, with
`u_n = 1 - u_c - u_m`: `D_cc + D_mc = K_cm u_n (S₂ - ε_c)` and `D_cm + D_mm = K_cm u_n (S₂ - ε_m)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), §3.3, equations (3.45)–(3.48) and (3.52). -/
theorem D_column_sums (uc um : ℝ) :
    p.Dcc uc um + p.Dmc uc um = p.Kcm * (1 - uc - um) * (p.S2 uc um - p.epsC) ∧
      p.Dcm uc um + p.Dmm uc um = p.Kcm * (1 - uc - um) * (p.S2 uc um - p.epsM) := by
  obtain ⟨h1, h2, h3, h4⟩ := p.D_factorization uc um
  rw [h1, h2, h3, h4]
  constructor <;> ring

/-- **Vanishing column sums on the saturated face.** If `u_c + u_m = 1`, then
`D_cc + D_mc = 0` and `D_cm + D_mm = 0`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), §3.3, statement after eq. (3.52). -/
theorem D_column_sums_eq_zero {uc um : ℝ} (hsum : uc + um = 1) :
    p.Dcc uc um + p.Dmc uc um = 0 ∧ p.Dcm uc um + p.Dmm uc um = 0 := by
  obtain ⟨h1, h2⟩ := p.D_column_sums uc um
  have hn : 1 - uc - um = 0 := by linarith
  rw [h1, h2, hn]
  constructor <;> ring

/-- **Signs of the mobility numerators.** If `K_cm ≤ K_cn ≤ K_mn`, `u_c, u_m ≥ 0` and
`u_c + u_m ≤ 1`, then `D_cc ≥ 0`, `D_cm ≤ 0`, `D_mc ≤ 0` and `D_mm ≥ 0`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), §3.3, display (3.58). -/
theorem D_signs (hK : p.Ordered) {uc um : ℝ} (huc : 0 ≤ uc) (hum : 0 ≤ um)
    (hsum : uc + um ≤ 1) :
    0 ≤ p.Dcc uc um ∧ p.Dcm uc um ≤ 0 ∧ p.Dmc uc um ≤ 0 ∧ 0 ≤ p.Dmm uc um := by
  have h1 := p.Kcm_pos
  have h2 := p.Kcn_pos
  have h3 := p.Kmn_pos
  have hcn : 0 ≤ p.Kcn - p.Kcm := sub_nonneg.2 hK.1
  have hmn : 0 ≤ p.Kmn - p.Kcm := sub_nonneg.2 (hK.1.trans hK.2)
  have hc1 : 0 ≤ 1 - uc := by linarith
  have hm1 : 0 ≤ 1 - um := by linarith
  have ha : 0 ≤ p.Kcm * uc + p.Kmn * (1 - uc) := by positivity
  have hb : 0 ≤ p.Kcm * um + p.Kcn * (1 - um) := by positivity
  unfold Dcc Dcm Dmc Dmm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mul_nonneg (mul_nonneg hcn huc) hum
    nlinarith [mul_nonneg ha hc1]
  · nlinarith [mul_nonneg ha huc, mul_nonneg (mul_nonneg hcn huc) hm1]
  · nlinarith [mul_nonneg hb hum, mul_nonneg (mul_nonneg hmn hum) hc1]
  · have := mul_nonneg (mul_nonneg hmn huc) hum
    nlinarith [mul_nonneg hb hm1]

/-- **Mobility coefficient `a_cc`.** `a_cc = D_cc / (K_cm² S₁)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.51a). -/
noncomputable def aCC (uc um : ℝ) : ℝ := p.Dcc uc um / (p.Kcm ^ 2 * p.S1 uc um)

/-- **Mobility coefficient `a_cm`.** `a_cm = D_cm / (K_cm² S₁)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.51a). -/
noncomputable def aCM (uc um : ℝ) : ℝ := p.Dcm uc um / (p.Kcm ^ 2 * p.S1 uc um)

/-- **Mobility coefficient `a_mc`.** `a_mc = D_mc / (K_cm² S₁)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.51b). -/
noncomputable def aMC (uc um : ℝ) : ℝ := p.Dmc uc um / (p.Kcm ^ 2 * p.S1 uc um)

/-- **Mobility coefficient `a_mm`.** `a_mm = D_mm / (K_cm² S₁)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.51b). -/
noncomputable def aMM (uc um : ℝ) : ℝ := p.Dmm uc um / (p.Kcm ^ 2 * p.S1 uc um)

/-- **Factorized mobility matrix.** If `S₁(u_c, u_m) ≠ 0` and `S₂(u_c, u_m) ≠ 0`, then with
`u_n = 1 - u_c - u_m`: `a_cc = S₂ / (K_cm S₁) (1 - u_c - u_n ε_c / S₂)`,
`a_cm = -S₂ / (K_cm S₁) u_c`, `a_mc = -S₂ / (K_cm S₁) u_m` and
`a_mm = S₂ / (K_cm S₁) (1 - u_m - u_n ε_m / S₂)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.54). -/
theorem mobility_factorization {uc um : ℝ} (h1 : p.S1 uc um ≠ 0) (h2 : p.S2 uc um ≠ 0) :
    p.aCC uc um = p.S2 uc um / (p.Kcm * p.S1 uc um) *
        (1 - uc - (1 - uc - um) * p.epsC / p.S2 uc um) ∧
      p.aCM uc um = -(p.S2 uc um / (p.Kcm * p.S1 uc um) * uc) ∧
      p.aMC uc um = -(p.S2 uc um / (p.Kcm * p.S1 uc um) * um) ∧
      p.aMM uc um = p.S2 uc um / (p.Kcm * p.S1 uc um) *
        (1 - um - (1 - uc - um) * p.epsM / p.S2 uc um) := by
  have h0 := p.Kcm_pos.ne'
  obtain ⟨e1, e2, e3, e4⟩ := p.D_factorization uc um
  unfold aCC aCM aMC aMM
  rw [e1, e2, e3, e4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- **Signs of the mobility coefficients.** If `K_cm ≤ K_cn ≤ K_mn`, `u_c, u_m ≥ 0` and
`u_c + u_m ≤ 1`, then `a_cc ≥ 0`, `a_cm ≤ 0`, `a_mc ≤ 0` and `a_mm ≥ 0`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), §3.3, display (3.58). -/
theorem mobility_signs (hK : p.Ordered) {uc um : ℝ} (huc : 0 ≤ uc) (hum : 0 ≤ um)
    (hsum : uc + um ≤ 1) :
    0 ≤ p.aCC uc um ∧ p.aCM uc um ≤ 0 ∧ p.aMC uc um ≤ 0 ∧ 0 ≤ p.aMM uc um := by
  obtain ⟨d1, d2, d3, d4⟩ := p.D_signs hK huc hum hsum
  have hden : 0 < p.Kcm ^ 2 * p.S1 uc um := by
    have := p.Kcm_pos
    have := p.S1_pos huc hum hsum
    positivity
  unfold aCC aCM aMC aMM
  exact ⟨div_nonneg d1 hden.le, div_nonpos_of_nonpos_of_nonneg d2 hden.le,
    div_nonpos_of_nonpos_of_nonneg d3 hden.le, div_nonneg d4 hden.le⟩

/-- **Reduced drag matrix.** With `u_n = 1 - u_c - u_m`, the matrix with rows
`(-(K_cm u_m + K_cn u_n), K_cm u_c, K_cn u_c)`, `(K_cm u_m, -(K_cm u_c + K_mn u_n), K_mn u_m)` and
`(1, 1, 1)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.34). -/
def dragMatrix (uc um : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(p.Kcm * um + p.Kcn * (1 - uc - um)), p.Kcm * uc, p.Kcn * uc;
    p.Kcm * um, -(p.Kcm * uc + p.Kmn * (1 - uc - um)), p.Kmn * um;
    1, 1, 1]

/-- **Closed-form drag inverse matrix.** With `u_n = 1 - u_c - u_m` and `k = K_cm² S₁`, the
matrix `k⁻¹ B`, where `B` has rows
`(-K_cm u_c - K_mn (1 - u_c), u_c (K_cn - K_cm), u_c k)`,
`(u_m (K_mn - K_cm), -K_cm u_m - K_cn (1 - u_m), u_m k)` and
`(K_cm (u_c + u_m) + K_mn u_n, K_cm (u_c + u_m) + K_cn u_n, u_n k)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.35). -/
noncomputable def dragInverse (uc um : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (p.Kcm ^ 2 * p.S1 uc um)⁻¹ •
    !![-p.Kcm * uc - p.Kmn * (1 - uc), uc * (p.Kcn - p.Kcm), uc * (p.Kcm ^ 2 * p.S1 uc um);
      um * (p.Kmn - p.Kcm), -p.Kcm * um - p.Kcn * (1 - um), um * (p.Kcm ^ 2 * p.S1 uc um);
      p.Kcm * (uc + um) + p.Kmn * (1 - uc - um), p.Kcm * (uc + um) + p.Kcn * (1 - uc - um),
        (1 - uc - um) * (p.Kcm ^ 2 * p.S1 uc um)]

/-- **Product of the drag matrix and its closed-form inverse.** If `S₁(u_c, u_m) ≠ 0`, then
`dragMatrix u_c u_m * dragInverse u_c u_m = 1`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), equations (3.34)–(3.36). -/
theorem dragMatrix_mul_dragInverse {uc um : ℝ} (hS : p.S1 uc um ≠ 0) :
    p.dragMatrix uc um * p.dragInverse uc um = 1 := by
  have hK := p.Kcm_pos.ne'
  have hk : p.Kcm ^ 2 * p.S1 uc um ≠ 0 := mul_ne_zero (pow_ne_zero 2 hK) hS
  have hkS : p.Kcm ^ 2 * p.S1 uc um =
      p.Kcm * p.Kcn * uc + p.Kcm * p.Kmn * um + p.Kcn * p.Kmn * (1 - uc - um) := by
    unfold S1
    field_simp
  unfold dragMatrix dragInverse
  rw [hkS] at hk ⊢
  rw [Matrix.mul_smul, inv_smul_eq_iff₀ hk]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- **Inverse of the reduced drag matrix.** If `S₁(u_c, u_m) ≠ 0`, then the reduced drag matrix
is invertible and its inverse is `dragInverse u_c u_m`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.35). -/
theorem dragMatrix_inv {uc um : ℝ} (hS : p.S1 uc um ≠ 0) :
    (p.dragMatrix uc um)⁻¹ = p.dragInverse uc um :=
  Matrix.inv_eq_right_inv (p.dragMatrix_mul_dragInverse hS)

/-- **First positivity polynomial.** `q₁(y) = 4 α_m (1 + ε_c (1 - y)) (4 α_c (1 + ε_m) -
2 θ α_m y² ε_m) - α_m² y² (θ (1 + ε_c (1 - y)) - 2 ε_m)²`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (4.3). -/
noncomputable def posPoly1 (y : ℝ) : ℝ :=
  4 * p.αm * (1 + p.epsC * (1 - y)) * (4 * p.αc * (1 + p.epsM) - 2 * p.θ * p.αm * y ^ 2 * p.epsM) -
    p.αm ^ 2 * y ^ 2 * (p.θ * (1 + p.epsC * (1 - y)) - 2 * p.epsM) ^ 2

/-- **Second positivity polynomial.** `q₂(y) = 4 α_m (1 + θ y)(1 + ε_c y)(4 α_c (1 + ε_m (1 - y)) -
2 θ α_m (1 - y)² ε_m) - (-2 α_c y ε_c + θ α_m (1 - y)(1 + ε_c y) - 2 α_m (1 - y)(1 + θ y) ε_m)²`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (4.4). -/
noncomputable def posPoly2 (y : ℝ) : ℝ :=
  4 * p.αm * (1 + p.θ * y) * (1 + p.epsC * y) *
      (4 * p.αc * (1 + p.epsM * (1 - y)) - 2 * p.θ * p.αm * (1 - y) ^ 2 * p.epsM) -
    (-2 * p.αc * y * p.epsC + p.θ * p.αm * (1 - y) * (1 + p.epsC * y) -
      2 * p.αm * (1 - y) * (1 + p.θ * y) * p.epsM) ^ 2

/-- **Positivity conditions on the pressure parameters.** Both positivity polynomials are
positive at every `y ∈ [0, 1]`: `q₁(y) > 0` and `q₂(y) > 0`. The source states them as positive
minima over `[0, 1]`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), equations (4.3)–(4.4). -/
def PositivityConditions : Prop :=
  (∀ y ∈ Icc (0 : ℝ) 1, 0 < p.posPoly1 y) ∧ ∀ y ∈ Icc (0 : ℝ) 1, 0 < p.posPoly2 y

/-- **Uniform form of the positivity conditions.** The positivity conditions hold exactly when
some `δ > 0` satisfies `δ ≤ q₁(y)` and `δ ≤ q₂(y)` for every `y ∈ [0, 1]`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), equations (4.3)–(4.4) and Remark 4.1. -/
theorem positivityConditions_iff :
    p.PositivityConditions ↔
      ∃ δ > 0, ∀ y ∈ Icc (0 : ℝ) 1, δ ≤ p.posPoly1 y ∧ δ ≤ p.posPoly2 y := by
  constructor
  · rintro ⟨h1, h2⟩
    have hc1 : Continuous p.posPoly1 := by unfold posPoly1; fun_prop
    have hc2 : Continuous p.posPoly2 := by unfold posPoly2; fun_prop
    have hne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
    obtain ⟨y1, hy1, hmin1⟩ := isCompact_Icc.exists_isMinOn hne hc1.continuousOn
    obtain ⟨y2, hy2, hmin2⟩ := isCompact_Icc.exists_isMinOn hne hc2.continuousOn
    refine ⟨min (p.posPoly1 y1) (p.posPoly2 y2), lt_min (h1 y1 hy1) (h2 y2 hy2),
      fun y hy => ⟨(min_le_left _ _).trans (isMinOn_iff.1 hmin1 y hy),
        (min_le_right _ _).trans (isMinOn_iff.1 hmin2 y hy)⟩⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨fun y hy => hδ.trans_le (h y hy).1, fun y hy => hδ.trans_le (h y hy).2⟩

/-- **Ellipticity polynomial `d_P`.** The polynomial that the source writes as `det(P̃)`,
`d_P(u_c, u_m) = 4 α_m (1 + θ u_c)(1 + ε_c (1 - u_m))(4 α_c (1 + ε_m (1 - u_c)) -
2 θ α_m u_m² ε_m) - (-2 α_c u_c ε_c + θ α_m u_m (1 + ε_c (1 - u_m)) -
2 α_m (1 + θ u_c) u_m ε_m)²`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), proof of Lemma 4.2, display after eq. (4.9). -/
noncomputable def detPtilde (uc um : ℝ) : ℝ :=
  4 * p.αm * (1 + p.θ * uc) * (1 + p.epsC * (1 - um)) *
      (4 * p.αc * (1 + p.epsM * (1 - uc)) - 2 * p.θ * p.αm * um ^ 2 * p.epsM) -
    (-2 * p.αc * uc * p.epsC + p.θ * p.αm * um * (1 + p.epsC * (1 - um)) -
      2 * p.αm * (1 + p.θ * uc) * um * p.epsM) ^ 2

/-- **`d_P` on the edge `u_c = 0`.** For every `y`, `d_P(0, y) = q₁(y)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), proof of Lemma 4.2, eq. (4.10). -/
theorem detPtilde_zero_left (y : ℝ) : p.detPtilde 0 y = p.posPoly1 y := by
  unfold detPtilde posPoly1
  ring

/-- **`d_P` on the saturated edge.** For every `y`, `d_P(y, 1 - y) = q₂(y)`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), proof of Lemma 4.2, eq. (4.11). -/
theorem detPtilde_one_sub (y : ℝ) : p.detPtilde y (1 - y) = p.posPoly2 y := by
  unfold detPtilde posPoly2
  ring

/-- **Positivity of `d_P` on the closed simplex.** If `K_cm ≤ K_cn ≤ K_mn`, the positivity
conditions hold, `u_c, u_m ≥ 0` and `u_c + u_m ≤ 1`, then `d_P(u_c, u_m) > 0`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), proof of Lemma 4.2, equations (4.10)–(4.11). -/
theorem detPtilde_pos (hK : p.Ordered) (hpos : p.PositivityConditions) {uc um : ℝ}
    (huc : 0 ≤ uc) (hum : 0 ≤ um) (hsum : uc + um ≤ 1) : 0 < p.detPtilde uc um := by
  obtain ⟨hec, hcm⟩ := p.eps_bounds hK
  have hem : 0 ≤ p.epsM := hec.trans hcm
  have key : (1 - um) * p.detPtilde uc um =
      (1 - um - uc) * p.detPtilde 0 um + uc * p.detPtilde (1 - um) um +
        (16 * p.αm * p.αc * p.θ * p.epsM * (1 + p.epsC * (1 - um)) +
          4 * (p.αc * p.epsC + p.αm * p.θ * um * p.epsM) ^ 2) * uc * (1 - um - uc) *
            (1 - um) := by
    unfold detPtilde
    ring
  have h1 : 0 < p.detPtilde 0 um := by
    rw [detPtilde_zero_left]
    exact hpos.1 um ⟨hum, by linarith⟩
  have h2 : 0 < p.detPtilde (1 - um) um := by
    have e := p.detPtilde_one_sub (1 - um)
    rw [sub_sub_cancel] at e
    rw [e]
    exact hpos.2 _ ⟨by linarith, by linarith⟩
  have hc : 0 ≤ 16 * p.αm * p.αc * p.θ * p.epsM * (1 + p.epsC * (1 - um)) +
      4 * (p.αc * p.epsC + p.αm * p.θ * um * p.epsM) ^ 2 := by
    have := p.αm_pos
    have := p.αc_pos
    have := p.θ_pos
    have : 0 ≤ 1 + p.epsC * (1 - um) := by nlinarith
    positivity
  rcases eq_or_lt_of_le (show 0 ≤ 1 - um by linarith) with hL | hL
  · have hu : uc = 0 := by linarith
    rw [hu]
    exact h1
  · have hx : 0 ≤ 1 - um - uc := by linarith
    have hprod : 0 < (1 - um) * p.detPtilde uc um := by
      rw [key]
      have h3 : 0 ≤ (16 * p.αm * p.αc * p.θ * p.epsM * (1 + p.epsC * (1 - um)) +
          4 * (p.αc * p.epsC + p.αm * p.θ * um * p.epsM) ^ 2) * uc * (1 - um - uc) *
            (1 - um) := by positivity
      rcases eq_or_lt_of_le huc with hu | hu
      · rw [← hu]
        nlinarith [mul_pos hL h1]
      · nlinarith [mul_nonneg hx h1.le, mul_pos hu h2]
    exact (pos_iff_pos_of_mul_pos hprod).1 hL

end Params

/-- **Closed state set.** The triples `(u_c, u_m, h)` with `u_c ≥ 0`, `u_m ≥ 0`,
`u_c + u_m ≤ 1` and `h ≥ 0`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (4.1a) and Theorem 4.3. -/
def closedState : Set (ℝ × ℝ × ℝ) :=
  {v | 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ v.1 + v.2.1 ≤ 1 ∧ 0 ≤ v.2.2}

/-- **Open state set `𝒟`.** The triples `(u_c, u_m, h)` with `u_c > 0`, `u_m > 0`,
`u_c + u_m < 1` and `h > 0`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (4.1a). -/
def openState : Set (ℝ × ℝ × ℝ) :=
  {v | 0 < v.1 ∧ 0 < v.2.1 ∧ v.1 + v.2.1 < 1 ∧ 0 < v.2.2}

/-- **Closure of the state set.** The closure of the open state set `𝒟` in `ℝ³` is the closed
state set.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (4.1a) and Theorem 4.3. -/
theorem closure_openState : closure openState = closedState := by
  have hcl : IsClosed closedState := by
    refine (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        ((isClosed_le (continuous_fst.add (continuous_fst.comp continuous_snd))
          continuous_const).inter (isClosed_le continuous_const
            (continuous_snd.comp continuous_snd))))
  refine Subset.antisymm (closure_minimal (fun v hv => ⟨hv.1.le, hv.2.1.le, hv.2.2.1.le,
    hv.2.2.2.le⟩) hcl) ?_
  intro v hv
  obtain ⟨h1, h2, h3, h4⟩ := hv
  let w : ℝ × ℝ × ℝ := (1 / 3, 1 / 3, 1)
  let γ : ℝ → ℝ × ℝ × ℝ := fun t => (1 - t) • v + t • w
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 v) := by
    have hc : Continuous γ := by fun_prop
    have h0 : γ 0 = v := by simp [γ]
    rw [← h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hγ ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  obtain ⟨ht0, ht1⟩ := ht
  have e1 : (γ t).1 = (1 - t) * v.1 + t * (1 / 3) := by simp [γ, w]
  have e2 : (γ t).2.1 = (1 - t) * v.2.1 + t * (1 / 3) := by simp [γ, w]
  have e3 : (γ t).2.2 = (1 - t) * v.2.2 + t * 1 := by simp [γ, w]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e2]; nlinarith
  · rw [e1, e2]; nlinarith
  · rw [e3]; nlinarith

/-- **Admissible reaction terms.** Reaction terms `f_c, f_m, f_h : ℝ³ → ℝ`, evaluated at
`(u_c, u_m, h)`, that are Lipschitz on the closed state set (for the maximum distance on `ℝ³`)
and satisfy, on the closed state set: `f_c ≥ 0` where `u_c = 0`, `f_m ≥ 0` where `u_m = 0`,
`f_c + f_m ≤ 0` where `u_c + u_m = 1`, and `f_h ≥ 0` where `h = 0`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), Theorem 4.3 and conditions (4.12a)–(4.12c), with `f_c + f_m`
in (4.12b). -/
structure ReactionHypotheses (fc fm fh : ℝ × ℝ × ℝ → ℝ) : Prop where
  lipschitz_c : ∃ L, LipschitzOnWith L fc closedState
  lipschitz_m : ∃ L, LipschitzOnWith L fm closedState
  lipschitz_h : ∃ L, LipschitzOnWith L fh closedState
  fc_nonneg : ∀ v ∈ closedState, v.1 = 0 → 0 ≤ fc v
  fm_nonneg : ∀ v ∈ closedState, v.2.1 = 0 → 0 ≤ fm v
  add_nonpos : ∀ v ∈ closedState, v.1 + v.2.1 = 1 → fc v + fm v ≤ 0
  fh_nonneg : ∀ v ∈ closedState, v.2.2 = 0 → 0 ≤ fh v

/-- **Admissible total flux.** A field `J_sum` with components `J t i x` (time `t`, coordinate
`i`, point `x`) is admissible on `Ω ⊆ ℝⁿ` when every component lies in `L²((0, T) × Ω)` for every
`T > 0`, and for almost every `t > 0` every component of `J_sum(t)` lies in `L²(Ω)` and
`∫_Ω ∑ᵢ J_sum(t)ᵢ Dφᵢ dx = 0` for every `φ ∈ L²(Ω)` whose weak partial derivatives `Dφᵢ` on `Ω`
lie in `L²(Ω)` (the condition `∇ · J_sum = 0` in `Ω` with `J_sum · ν = 0` on `∂Ω`, written
weakly). Integrals are Lebesgue integrals, taken to be `0` when the integrand is not integrable.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), eq. (3.51d), Remark 3.6 and Theorem 4.3. -/
def TotalFluxAdmissible {N : ℕ} (Ω : Set (E N)) (J : ℝ → Fin N → E N → ℝ) : Prop :=
  (∀ T > 0, ∀ i, MemLp (fun q : ℝ × E N => J q.1 i q.2) 2
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict Ω))) ∧
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), (∀ i, MemLp (J t i) 2 (volume.restrict Ω)) ∧
      ∀ (φ : E N → ℝ) (Dφ : Fin N → E N → ℝ), MemLp φ 2 (volume.restrict Ω) →
        (∀ i, MemLp (Dφ i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i φ (Dφ i)) →
          ∫ x in Ω, ∑ i, J t i x * Dφ i x = 0

/-- **Admissible initial datum.** Initial data `(u_c0, u_m0, h_0)` on `Ω` with
`u_c0, u_m0 ∈ L^∞(Ω)`, `h_0 ∈ L²(Ω)` and `(u_c0, u_m0, h_0)(x)` in the closed state set for
almost every `x ∈ Ω`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), Theorem 4.3. -/
def IsInitialDatum {N : ℕ} (Ω : Set (E N)) (uc0 um0 h0 : E N → ℝ) : Prop :=
  MemLp uc0 ⊤ (volume.restrict Ω) ∧ MemLp um0 ⊤ (volume.restrict Ω) ∧
    MemLp h0 2 (volume.restrict Ω) ∧
    ∀ᵐ x ∂(volume.restrict Ω), (uc0 x, um0 x, h0 x) ∈ closedState

namespace Params

variable (p : Params)

/-- **Glioma flux.** For values `u_c, u_m, h`, gradient components `du_c, du_m, dh` and a total
flux component `j`, the flux component
`a_cc (2 α_c u_c + g(h)) du_c + a_cc u_c g'(h) dh + a_cm (θ α_m u_m² du_c +
2 α_m (1 + θ u_c) u_m du_m) - j u_c`, that is
`a_cc gradPressureC + a_cm gradPressureM - j u_c`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), equations (3.51a) and (4.14a). -/
noncomputable def fluxC (uc um h duc dum dh j : ℝ) : ℝ :=
  p.aCC uc um * p.gradPressureC uc h duc dh + p.aCM uc um * p.gradPressureM uc um duc dum -
    j * uc

/-- **Normal-tissue flux.** For values `u_c, u_m, h`, gradient components `du_c, du_m, dh` and a
total flux component `j`, the flux component
`a_mc gradPressureC + a_mm gradPressureM - j u_m`.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), equations (3.51b) and (4.14b). -/
noncomputable def fluxM (uc um h duc dum dh j : ℝ) : ℝ :=
  p.aMC uc um * p.gradPressureC uc h duc dh + p.aMM uc um * p.gradPressureM uc um duc dum -
    j * um

end Params

/-- **Global weak solution of the glioma–acidity system.** Functions `u_c, u_m, h` of time and
space with spatial gradient witnesses `Du_c, Du_m, Dh` (components `Du t i x`) form a global weak
solution on `[0, ∞) × Ω` of the no-flux problem for
`∂ₜu_c = ∇ · (a_cc ∇(u_c τ_c) + a_cm ∇(u_m τ_m) - J_sum u_c) + f_c`,
`∂ₜu_m = ∇ · (a_mc ∇(u_c τ_c) + a_mm ∇(u_m τ_m) - J_sum u_m) + f_m` and
`∂ₜh = D_h Δh + f_h`, with reaction terms evaluated at `(u_c, u_m, h)` and initial data
`(u_c0, u_m0, h_0)`, when:

1. `(u_c, u_m, h)(t, x)` lies in the closed state set for almost every `(t, x) ∈ (0, ∞) × Ω`;
2. for every `T > 0`, `u_c`, `u_m`, `h` and every component of `Du_c`, `Du_m`, `Dh` lie in
    `L²((0, T) × Ω)`;
3. for almost every `t > 0`, each of `u_c(t)`, `u_m(t)`, `h(t)` lies in `L²(Ω)`, the components of
    its gradient witness at `t` lie in `L²(Ω)`, and the `i`-th component is the weak partial
    derivative `∂ᵢ` of it on `Ω` (`IsWeakPartialDerivOn`);
4. for every `φ ∈ L²(Ω)` whose weak partial derivatives `Dφᵢ` on `Ω` lie in `L²(Ω)` and every
    smooth compactly supported `ψ : ℝ → ℝ`,
    `-∫_{(0,∞)} ψ'(t) (∫_Ω u_c(t) φ) dt - ψ(0) ∫_Ω u_c0 φ =
    ∫_{(0,∞)} ψ(t) (-∫_Ω ∑ᵢ F_c(t)ᵢ Dφᵢ + ∫_Ω f_c(u_c, u_m, h)(t) φ) dt`, where `F_c(t)ᵢ` is
    `fluxC` at the values, the `i`-th gradient components and `J_sum(t)ᵢ`; the same holds for
    `u_m` with `fluxM`, `f_m`, `u_m0`, and for `h` with flux `D_h Dh(t)ᵢ`, `f_h`, `h_0`.

Integrals are Lebesgue integrals, taken to be `0` when the integrand is not integrable.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), Theorem 4.3: regularity (4.13) and weak equations
(4.14a)–(4.14c) for system (3.51a)–(3.51c), (3.11), with the time derivative tested against `ψ`
and the initial data entering through `ψ(0)`. -/
def IsWeakSolution {N : ℕ} (p : Params) (Ω : Set (E N)) (fc fm fh : ℝ × ℝ × ℝ → ℝ)
    (J : ℝ → Fin N → E N → ℝ) (uc0 um0 h0 : E N → ℝ) (uc um h : ℝ → E N → ℝ)
    (Duc Dum Dh : ℝ → Fin N → E N → ℝ) : Prop :=
  (∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict Ω)),
      (uc q.1 q.2, um q.1 q.2, h q.1 q.2) ∈ closedState) ∧
  (∀ T > 0,
      MemLp (fun q : ℝ × E N => uc q.1 q.2) 2
        ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict Ω)) ∧
      MemLp (fun q : ℝ × E N => um q.1 q.2) 2
        ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict Ω)) ∧
      MemLp (fun q : ℝ × E N => h q.1 q.2) 2
        ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict Ω)) ∧
      ∀ i, MemLp (fun q : ℝ × E N => Duc q.1 i q.2) 2
          ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict Ω)) ∧
        MemLp (fun q : ℝ × E N => Dum q.1 i q.2) 2
          ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict Ω)) ∧
        MemLp (fun q : ℝ × E N => Dh q.1 i q.2) 2
          ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict Ω))) ∧
  (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      (MemLp (uc t) 2 (volume.restrict Ω) ∧ ∀ i, MemLp (Duc t i) 2 (volume.restrict Ω) ∧
        IsWeakPartialDerivOn Ω i (uc t) (Duc t i)) ∧
      (MemLp (um t) 2 (volume.restrict Ω) ∧ ∀ i, MemLp (Dum t i) 2 (volume.restrict Ω) ∧
        IsWeakPartialDerivOn Ω i (um t) (Dum t i)) ∧
      (MemLp (h t) 2 (volume.restrict Ω) ∧ ∀ i, MemLp (Dh t i) 2 (volume.restrict Ω) ∧
        IsWeakPartialDerivOn Ω i (h t) (Dh t i))) ∧
  ∀ (φ : E N → ℝ) (Dφ : Fin N → E N → ℝ), MemLp φ 2 (volume.restrict Ω) →
    (∀ i, MemLp (Dφ i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i φ (Dφ i)) →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (-(∫ t in Ioi (0 : ℝ), deriv ψ t * (∫ x in Ω, uc t x * φ x)) -
          ψ 0 * (∫ x in Ω, uc0 x * φ x) =
        ∫ t in Ioi (0 : ℝ), ψ t *
          (-(∫ x in Ω, ∑ i, p.fluxC (uc t x) (um t x) (h t x) (Duc t i x) (Dum t i x)
              (Dh t i x) (J t i x) * Dφ i x) +
            (∫ x in Ω, fc (uc t x, um t x, h t x) * φ x))) ∧
      (-(∫ t in Ioi (0 : ℝ), deriv ψ t * (∫ x in Ω, um t x * φ x)) -
          ψ 0 * (∫ x in Ω, um0 x * φ x) =
        ∫ t in Ioi (0 : ℝ), ψ t *
          (-(∫ x in Ω, ∑ i, p.fluxM (uc t x) (um t x) (h t x) (Duc t i x) (Dum t i x)
              (Dh t i x) (J t i x) * Dφ i x) +
            (∫ x in Ω, fm (uc t x, um t x, h t x) * φ x))) ∧
      (-(∫ t in Ioi (0 : ℝ), deriv ψ t * (∫ x in Ω, h t x * φ x)) -
          ψ 0 * (∫ x in Ω, h0 x * φ x) =
        ∫ t in Ioi (0 : ℝ), ψ t *
          (-(∫ x in Ω, ∑ i, p.Dh * Dh t i x * Dφ i x) +
            (∫ x in Ω, fh (uc t x, um t x, h t x) * φ x)))

/-- **Weak solution with a dual time derivative and an $L^2$ initial trace.** Functions
$u_c, u_m, h$ with gradient witnesses $Du_c, Du_m, Dh$ form a global weak solution of the
no-flux problem on the spatial domain $\Omega$ (`IsWeakSolution`), and each component $u$
($u_c$, $u_m$ or $h$, with initial datum $u_0$ equal to $u_{c0}$, $u_{m0}$ or $h_0$) also
satisfies:

1. for every $T>0$ there is $c\in L^2(0,T)$ with
    $|\int_{(0,T)}\psi'(t)(\int_\Omega u(t)\phi)dt|\le\int_{(0,T)}|\psi(t)|c(t)\|\phi\|_{H^1}dt$
    for every smooth $\psi:\mathbb R\to\mathbb R$ whose support is compact and contained in
    $(0,T)$ and every $\phi\in L^2(\Omega)$ whose weak partial derivatives $D\phi_i$ on $\Omega$
    lie in $L^2(\Omega)$, where
    $\|\phi\|_{H^1}=(\int_\Omega\phi^2+\sum_i\int_\Omega D\phi_i^2)^{1/2}$ (that is,
    $\partial_tu\in L^2(0,T;H^1(\Omega)')$);
2. $\int_\Omega(u(t)-u_0)^2\to0$ as $t\to0^+$ outside a null set of times (the initial datum is
    taken in $L^2(\Omega)$).

Integrals are Lebesgue integrals, taken to be $0$ when the integrand is not integrable.

Source: P. Kumar, C. Surulescu, A. Zhigun, *Multiphase modelling of glioma pseudopalisading under
acidosis*, arXiv:2106.15241 (2021), Theorem 4.3: regularity (4.13) and weak equations
(4.14a)–(4.14c), with the initial data taken in $L^2(\Omega)$. -/
def IsDualWeakSolution {N : ℕ} (p : Params) (Ω : Set (E N)) (fc fm fh : ℝ × ℝ × ℝ → ℝ)
    (J : ℝ → Fin N → E N → ℝ) (uc0 um0 h0 : E N → ℝ) (uc um h : ℝ → E N → ℝ)
    (Duc Dum Dh : ℝ → Fin N → E N → ℝ) : Prop :=
  IsWeakSolution p Ω fc fm fh J uc0 um0 h0 uc um h Duc Dum Dh ∧
  ∀ k : Fin 3,
    (∀ T > 0, ∃ c : ℝ → ℝ, MemLp c 2 (volume.restrict (Ioo (0 : ℝ) T)) ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 T →
      ∀ (φ : E N → ℝ) (Dφ : Fin N → E N → ℝ), MemLp φ 2 (volume.restrict Ω) →
        (∀ i, MemLp (Dφ i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i φ (Dφ i)) →
        |∫ t in Ioo (0 : ℝ) T, deriv ψ t * ∫ x in Ω, ![uc, um, h] k t x * φ x| ≤
          ∫ t in Ioo (0 : ℝ) T, |ψ t| * c t *
            Real.sqrt ((∫ x in Ω, φ x ^ 2) + ∑ i, ∫ x in Ω, Dφ i x ^ 2)) ∧
    Tendsto (fun t => ∫ x in Ω, (![uc, um, h] k t x - ![uc0, um0, h0] k x) ^ 2)
      (ae (volume.restrict (Ioi (0 : ℝ))) ⊓ 𝓝[>] 0) (𝓝 0)

end Domains.Biology.CancerGenomics.MultiphaseGliomaAcidity

end
