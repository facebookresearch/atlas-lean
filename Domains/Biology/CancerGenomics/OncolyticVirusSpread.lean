/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equilibria and spreading speeds of the oncolytic virus infection model

Morselli, Delitala and Frascoli study uninfected tumour cells `u` and virus-infected tumour cells
`i` with the spatially homogeneous system

`du/dt = p u (1 − (u + i)/K) − (β/K) u i`, `di/dt = (β/K) u i − q i`.

This module formalizes the local analysis of that system and the algebra behind its spreading
speeds:

* `fieldU`, `fieldI`: the vector field; `jacobian`: its Jacobian, with `hasDerivAt_fieldU_u`,
  `hasDerivAt_fieldU_i`, `hasDerivAt_fieldI_u` and `hasDerivAt_fieldI_i` pinning every entry to
  the actual partial derivative.
* `isEquilibrium_origin`, `isEquilibrium_capacity`, `isEquilibrium_interior`: each of the three
  candidate states is an equilibrium (this does not show the list is exhaustive or distinct; at
  `β = q` the coexistence candidate coincides with `(K, 0)`), with `interiorI_pos_iff` (the
  coexistence candidate is positive iff `β > q`).
* `trace_jacobian_interior` and `det_jacobian_interior`: trace `−pq/β` and determinant
  `pq(β − q)/β` at the coexistence state; `re_neg_of_charEq` and `interior_eigen_re_neg`: for
  `β > q` every characteristic root there has negative real part (linearized stability; the
  nonlinear flow is not treated).
* `exists_pos_root_iff`: the linear dispersion relation `D λ² − c λ + r = 0` has a positive root
  iff `c ≥ 2 √(D r)`. This is a criterion for positive exponential solutions of the linearized
  equation, not a nonlinear wave-existence or speed-selection result.
* `sharpFront`: an explicit sharp travelling front of the degenerate scalar equation at speed
  `√(D p / 2)`, with `sharpFront_ode` verifying the travelling-wave equation on its smooth branch
  behind the edge. The degenerate speed is not a consequence of `exists_pos_root_iff`.

That `√(D p / 2)` is the minimal speed of the degenerate equation, the evolution of compactly
supported initial data into sharp fronts, a weak formulation of the front across its edge, and the
travelling-wave behaviour of the full spatial systems are not formalized here. The scalar
Fisher–KPP threshold is proved in the modules `Domains.Biology.Dynamics.FisherKPPClassification`
(`two_mul_sqrt_le_of_isFront`) and `Domains.Biology.Dynamics.FisherKPPExistence`
(`exists_isFront_two_mul_sqrt`).

## References

* D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for spatial
  dynamics of infection by oncolytic viruses", Bull. Math. Biol. 85 (2023), article 92, Section 3:
  Eq. (8) the scalar Fisher–KPP equation, Eq. (9) the degenerate scalar equation, Eq. (10) the
  homogeneous system and Eq. (11) the coexistence state.
-/

open Real

namespace Domains.Biology.CancerGenomics.OncolyticVirusSpread

variable (p q β K : ℝ)

/-- The uninfected-cell component `p u (1 − (u + i)/K) − (β/K) u i` of the vector field.

Source: D. Morselli, M. E. Delitala and F. Frascoli, "Agent-based and continuum models for spatial
dynamics of infection by oncolytic viruses", Bull. Math. Biol. 85 (2023), article 92, Section 3,
Eq. (10) (the spatially homogeneous system). -/
noncomputable def fieldU (u i : ℝ) : ℝ := p * u * (1 - (u + i) / K) - β / K * u * i

/-- The infected-cell component `(β/K) u i − q i` of the vector field.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, Eq. (10) (the spatially homogeneous system). -/
noncomputable def fieldI (u i : ℝ) : ℝ := β / K * u * i - q * i

/-- The Jacobian of the vector field at `(u, i)`, rows `(∂u̇/∂u, ∂u̇/∂i)` and `(∂i̇/∂u, ∂i̇/∂i)`.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, Eq. (10) and the linear stability analysis that follows it. -/
noncomputable def jacobian (u i : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p * (1 - (u + i) / K) - p * u / K - β * i / K, -((p + β) * u / K);
     β * i / K, β * u / K - q]

/-- The coexistence state `(qK/β, pK(β − q)/(β(β + p)))`.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, Eq. (11) (the coexistence equilibrium). -/
noncomputable def interiorU : ℝ := q * K / β

/-- The infected coordinate of the coexistence state.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, Eq. (11) (the coexistence equilibrium). -/
noncomputable def interiorI : ℝ := p * K * (β - q) / (β * (β + p))

/-! ### The Jacobian entries are the partial derivatives -/

/-- `∂u̇/∂u`. Derived here. -/
theorem hasDerivAt_fieldU_u (u i : ℝ) :
    HasDerivAt (fun u => fieldU p β K u i) (jacobian p q β K u i 0 0) u := by
  have e : (fun u => fieldU p β K u i) =
      fun u => (p - p * i / K - β * i / K) * u - p / K * (u * u) := by
    funext u; unfold fieldU; ring
  rw [e]
  have h := HasDerivAt.sub (HasDerivAt.const_mul (p - p * i / K - β * i / K) (hasDerivAt_id u))
    (HasDerivAt.const_mul (p / K) (HasDerivAt.mul (hasDerivAt_id u) (hasDerivAt_id u)))
  refine HasDerivAt.congr_deriv h ?_
  simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one, id]
  ring

/-- `∂u̇/∂i`. Derived here. -/
theorem hasDerivAt_fieldU_i (u i : ℝ) :
    HasDerivAt (fun i => fieldU p β K u i) (jacobian p q β K u i 0 1) i := by
  have e : (fun i => fieldU p β K u i) =
      fun i => (p * u - p * u * u / K) - (p * u / K + β / K * u) * i := by
    funext i; unfold fieldU; ring
  rw [e]
  have h := HasDerivAt.const_sub (p * u - p * u * u / K)
    (HasDerivAt.const_mul (p * u / K + β / K * u) (hasDerivAt_id i))
  refine HasDerivAt.congr_deriv h ?_
  simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- `∂i̇/∂u`. Derived here. -/
theorem hasDerivAt_fieldI_u (u i : ℝ) :
    HasDerivAt (fun u => fieldI q β K u i) (jacobian p q β K u i 1 0) u := by
  have e : (fun u => fieldI q β K u i) = fun u => β / K * i * u - q * i := by
    funext u; unfold fieldI; ring
  rw [e]
  have h := HasDerivAt.sub_const (q * i) (HasDerivAt.const_mul (β / K * i) (hasDerivAt_id u))
  refine HasDerivAt.congr_deriv h ?_
  simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- `∂i̇/∂i`. Derived here. -/
theorem hasDerivAt_fieldI_i (u i : ℝ) :
    HasDerivAt (fun i => fieldI q β K u i) (jacobian p q β K u i 1 1) i := by
  have e : (fun i => fieldI q β K u i) = fun i => (β / K * u - q) * i := by
    funext i; unfold fieldI; ring
  rw [e]
  have h := (hasDerivAt_id i).const_mul (β / K * u - q)
  refine h.congr_deriv ?_
  simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-! ### Equilibria -/

/-- The origin is an equilibrium.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, Eqs. (10)–(11) (the equilibria). -/
theorem isEquilibrium_origin : fieldU p β K 0 0 = 0 ∧ fieldI q β K 0 0 = 0 := by
  constructor <;> simp [fieldU, fieldI]

/-- The tumour at carrying capacity `(K, 0)` is an equilibrium.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, Eqs. (10)–(11) (the equilibria). -/
theorem isEquilibrium_capacity (hK : K ≠ 0) : fieldU p β K K 0 = 0 ∧ fieldI q β K K 0 = 0 := by
  constructor
  · simp [fieldU, div_self hK]
  · simp [fieldI]

/-- The coexistence state `(qK/β, pK(β − q)/(β(β + p)))` is an equilibrium.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, Eq. (11) (the coexistence equilibrium). -/
theorem isEquilibrium_interior (hβ : β ≠ 0) (hβp : β + p ≠ 0) (hK : K ≠ 0) :
    fieldU p β K (interiorU q β K) (interiorI p q β K) = 0 ∧
      fieldI q β K (interiorU q β K) (interiorI p q β K) = 0 := by
  constructor
  · unfold fieldU interiorU interiorI
    field_simp
    ring
  · unfold fieldI interiorU interiorI
    field_simp
    ring

/-- With `p, q, β, K > 0`, the infected coordinate of the coexistence state is positive iff
`β > q`; otherwise it is not positive.

Derived here. -/
theorem interiorI_pos_iff (hp : 0 < p) (hβ : 0 < β) (hK : 0 < K) :
    0 < interiorI p q β K ↔ q < β := by
  unfold interiorI
  have hden : 0 < β * (β + p) := by positivity
  rw [div_pos_iff_of_pos_right hden]
  constructor
  · intro h
    by_contra hle
    replace hle := not_lt.mp hle
    have : p * K * (β - q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  · intro h
    have : 0 < β - q := by linarith
    positivity

/-! ### Linear stability -/

/-- The Jacobian at the origin is `diag(p, −q)`.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3 (the eigenvalues `p` and `−q` at the origin). -/
theorem jacobian_origin : jacobian p q β K 0 0 = !![p, 0; 0, -q] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [jacobian]

/-- The Jacobian at `(K, 0)` is upper triangular with diagonal `−p` and `β − q`.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3 (the eigenvalues `−p` and `β − q` at `(K, 0)`). -/
theorem jacobian_capacity (hK : K ≠ 0) :
    jacobian p q β K K 0 = !![-p, -(p + β); 0, β - q] := by
  have h1 : (K + 0) / K = 1 := by rw [add_zero, div_self hK]
  have h2 : p * K / K = p := by field_simp
  have h3 : (p + β) * K / K = p + β := by field_simp
  have h4 : β * K / K = β := by field_simp
  simp only [jacobian, h1, h2, h3, h4]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- At the coexistence state the Jacobian has trace `−pq/β`.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3 (the trace at the coexistence equilibrium). -/
theorem trace_jacobian_interior (hβ : β ≠ 0) (hβp : β + p ≠ 0) (hK : K ≠ 0) :
    (jacobian p q β K (interiorU q β K) (interiorI p q β K)).trace = -(p * q / β) := by
  rw [Matrix.trace_fin_two]
  simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, interiorU, interiorI]
  field_simp
  ring

/-- At the coexistence state the Jacobian has determinant `pq(β − q)/β`.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3 (the determinant at the coexistence equilibrium). -/
theorem det_jacobian_interior (hβ : β ≠ 0) (hβp : β + p ≠ 0) (hK : K ≠ 0) :
    (jacobian p q β K (interiorU q β K) (interiorI p q β K)).det = p * q * (β - q) / β := by
  rw [Matrix.det_fin_two]
  simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, interiorU, interiorI]
  field_simp
  ring

/-- **Negative trace and positive determinant give stable eigenvalues.** Every complex root `z` of
the characteristic equation `z² − t z + d = 0` of a real `2 × 2` matrix with trace `t < 0` and
determinant `d > 0` has negative real part.

Derived here. -/
theorem re_neg_of_charEq {t d : ℝ} (ht : t < 0) (hd : 0 < d) {z : ℂ}
    (hz : z ^ 2 - t * z + d = 0) : z.re < 0 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.zero_im] at hre him
  by_contra hnot
  replace hnot := not_lt.mp hnot
  have him' : z.im * (2 * z.re - t) = 0 := by linarith
  have hpos : 0 < 2 * z.re - t := by linarith
  have hy : z.im = 0 := by
    rcases mul_eq_zero.mp him' with h | h
    · exact h
    · linarith
  rw [hy] at hre
  nlinarith

/-- **The coexistence state is linearly stable for `β > q`.** With `p, q, β, K > 0` and `β > q`,
every complex root of the characteristic equation `z² − (tr J) z + det J = 0` of the Jacobian at
the coexistence state has negative real part. This is a statement about the linearization; the
nonlinear flow is not treated.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, after Eq. (11) (stability of the coexistence equilibrium for `β > q`). -/
theorem interior_eigen_re_neg (hp : 0 < p) (hq : 0 < q) (hβ : 0 < β) (hK : 0 < K)
    (hqβ : q < β) {z : ℂ}
    (hz : z ^ 2 - ((jacobian p q β K (interiorU q β K) (interiorI p q β K)).trace : ℂ) * z
      + (jacobian p q β K (interiorU q β K) (interiorI p q β K)).det = 0) :
    z.re < 0 := by
  have hβp : β + p ≠ 0 := by positivity
  rw [trace_jacobian_interior p q β K hβ.ne' hβp hK.ne',
    det_jacobian_interior p q β K hβ.ne' hβp hK.ne'] at hz
  refine re_neg_of_charEq (t := -(p * q / β)) (d := p * q * (β - q) / β) ?_ ?_ ?_
  · have : 0 < p * q / β := by positivity
    linarith
  · have : 0 < β - q := by linarith
    positivity
  · exact_mod_cast hz

/-! ### Linear spreading speeds -/

/-- **The linear dispersion rule.** For `D, r > 0` the dispersion relation `D λ² − c λ + r = 0` of
`∂ₜw = D ∂ₓₓw + r w` has a positive root `λ` iff `c ≥ 2 √(D r)`; so `2 √(D r)` is the least speed of
a positive exponential front of the linearized equation.

Derived here: the source reads the speeds `2 √(D_u p)` and `2 √(D_i (β û/K − q))` off this
relation.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, after Eq. (8) (the linear spreading speeds). -/
theorem exists_pos_root_iff {D r c : ℝ} (hD : 0 < D) (hr : 0 < r) :
    (∃ l : ℝ, 0 < l ∧ D * l ^ 2 - c * l + r = 0) ↔ 2 * √(D * r) ≤ c := by
  constructor
  · rintro ⟨l, hl, h⟩
    have hc : 0 < c := by
      have : c * l = D * l ^ 2 + r := by linarith
      have hpos : 0 < D * l ^ 2 + r := by positivity
      by_contra hc
      replace hc := not_lt.mp hc
      nlinarith
    have hdisc : 4 * (D * r) ≤ c ^ 2 := by nlinarith [sq_nonneg (2 * D * l - c)]
    have hs : √(D * r) ≤ c / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    linarith
  · intro hc
    have hDr : 0 < D * r := by positivity
    have hsq : 0 < √(D * r) := Real.sqrt_pos.mpr hDr
    have hc0 : 0 < c := by linarith
    have hdisc : 0 ≤ c ^ 2 - 4 * (D * r) := by
      have h2 : (2 * √(D * r)) ^ 2 ≤ c ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hc 2
      have h3 : (2 * √(D * r)) ^ 2 = 4 * (D * r) := by
        rw [mul_pow, Real.sq_sqrt hDr.le]; ring
      linarith
    set s := √(c ^ 2 - 4 * (D * r)) with hs_def
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = c ^ 2 - 4 * (D * r) := Real.sq_sqrt hdisc
    refine ⟨(c + s) / (2 * D), by positivity, ?_⟩
    field_simp
    nlinarith [hs2]

/-- The linearized growth rate `β û / K − q` of infected cells invading uninfected tissue held at
density `û`; at `û = K` it is `β − q`.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3 (the infected-cell invasion speed). -/
theorem infectedRate_capacity (hK : K ≠ 0) : β * K / K - q = β - q := by
  field_simp

/-! ### The sharp front of the degenerate equation -/

/-- The decay rate `√(p / (2 D))` of the explicit sharp front behind its edge.

Derived here: the source reports the minimal speed and the sharpness of the front but does not
display this profile or its rate.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, Eq. (9) (the degenerate scalar equation). -/
noncomputable def sharpRate (D : ℝ) : ℝ := √(p / (2 * D))

/-- The speed `√(D p / 2)` of the sharp front.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, after Eq. (9) (the reported minimal speed `√(D p / 2)`, citing Aronson and Newman). -/
noncomputable def sharpSpeed (D : ℝ) : ℝ := √(D * p / 2)

/-- The smooth branch `K (1 − exp(a ξ))`, `a = √(p / (2 D))`, of the sharp front behind its edge,
in the travelling coordinate `ξ = x − c t`.

Derived here: the source does not display this profile.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, Eq. (9) (the degenerate scalar equation). -/
noncomputable def sharpProfile (D ξ : ℝ) : ℝ := K * (1 - exp (sharpRate p D * ξ))

/-- The sharp front: `sharpProfile` for `ξ ≤ 0` and `0` ahead of the edge. It vanishes on the
forward half-line and tends to `K` as `ξ → −∞`; it is not differentiable at the edge (left slope
`−K a`, right slope `0`), and a weak formulation across the edge is not formalized.

Derived here: the source reports that fronts are sharp but does not display this profile.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, Eq. (9) and the sharpness of its fronts reported after it. -/
noncomputable def sharpFront (D ξ : ℝ) : ℝ := if ξ ≤ 0 then sharpProfile p K D ξ else 0

/-- The sharp front vanishes ahead of its edge and at the edge, and is positive behind it.

Derived here. -/
theorem sharpFront_support {D : ℝ} (hp : 0 < p) (hK : 0 < K) (hD : 0 < D) (ξ : ℝ) :
    (0 ≤ ξ → sharpFront p K D ξ = 0) ∧ (ξ < 0 → 0 < sharpFront p K D ξ) := by
  have ha : 0 < sharpRate p D := Real.sqrt_pos.mpr (by positivity)
  constructor
  · intro hξ
    unfold sharpFront sharpProfile
    split_ifs with h
    · have : ξ = 0 := le_antisymm h hξ
      simp [this]
    · rfl
  · intro hξ
    unfold sharpFront sharpProfile
    simp only [hξ.le, ↓reduceIte]
    have : exp (sharpRate p D * ξ) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (mul_neg_of_pos_of_neg ha hξ)
    have : 0 < 1 - exp (sharpRate p D * ξ) := by linarith
    positivity

/-- The speed and the decay rate satisfy `c a = p / 2`.

Derived here. -/
theorem sharpSpeed_mul_sharpRate {D : ℝ} (hp : 0 < p) (hD : 0 < D) :
    sharpSpeed p D * sharpRate p D = p / 2 := by
  unfold sharpSpeed sharpRate
  rw [← Real.sqrt_mul (by positivity)]
  have : D * p / 2 * (p / (2 * D)) = (p / 2) ^ 2 := by field_simp
  rw [this, Real.sqrt_sq (by positivity)]

/-- **The sharp front solves its travelling-wave equation behind the edge.** For `p, K, D > 0`,
the branch `U ξ = K (1 − exp(a ξ))` has derivative `U' ξ = −K a exp(a ξ)`, its flux `U U'` has
derivative `F' ξ = −K² a² (exp(a ξ) − 2 exp(2 a ξ))`, and these satisfy the travelling-wave equation
`(D/K) F' + c U' + p U (1 − U/K) = 0` of `∂ₜu = (D/K) ∂ₓ(u ∂ₓu) + p u (1 − u/K)` at speed
`c = √(D p / 2)`.

The derivatives are those of the smooth branch: the piecewise front satisfies the equation
classically behind the edge and is identically zero ahead of it.

Derived here: the source reports the minimal speed and the sharpness of the front; the explicit
profile and this verification are derived.

Source: D. Morselli, M. E. Delitala and F. Frascoli, Bull. Math. Biol. 85 (2023), article 92,
Section 3, Eq. (9) and the minimal speed `√(D p / 2)` reported after it. -/
theorem sharpFront_ode {D : ℝ} (hp : 0 < p) (hK : 0 < K) (hD : 0 < D) (ξ : ℝ) :
    let a := sharpRate p D
    HasDerivAt (sharpProfile p K D) (-(K * a * exp (a * ξ))) ξ ∧
      HasDerivAt (fun x => sharpProfile p K D x * -(K * a * exp (a * x)))
        (-(K ^ 2 * a ^ 2 * (exp (a * ξ) - 2 * exp (2 * (a * ξ))))) ξ ∧
      D / K * -(K ^ 2 * a ^ 2 * (exp (a * ξ) - 2 * exp (2 * (a * ξ))))
        + sharpSpeed p D * -(K * a * exp (a * ξ))
        + p * sharpProfile p K D ξ * (1 - sharpProfile p K D ξ / K) = 0 := by
  intro a
  have hE : ∀ x, HasDerivAt (fun x => exp (a * x)) (exp (a * x) * a) x := fun x => by
    simpa using HasDerivAt.exp (HasDerivAt.const_mul a (hasDerivAt_id x))
  have hU : ∀ x, HasDerivAt (sharpProfile p K D) (-(K * a * exp (a * x))) x := fun x => by
    have h := HasDerivAt.const_mul K (HasDerivAt.const_sub 1 (hE x))
    refine HasDerivAt.congr_deriv h ?_
    ring
  have ha2 : a ^ 2 = p / (2 * D) := Real.sq_sqrt (by positivity)
  have hca : sharpSpeed p D * a = p / 2 := sharpSpeed_mul_sharpRate p hp hD
  refine ⟨hU ξ, ?_, ?_⟩
  · have hU' : HasDerivAt (fun x => -(K * a * exp (a * x))) (-(K * a * (exp (a * ξ) * a))) ξ :=
      HasDerivAt.neg (HasDerivAt.const_mul (K * a) (hE ξ))
    have h := HasDerivAt.mul (hU ξ) hU'
    refine HasDerivAt.congr_deriv h ?_
    have h2 : exp (2 * (a * ξ)) = exp (a * ξ) * exp (a * ξ) := by
      rw [← Real.exp_add]; ring_nf
    unfold sharpProfile
    rw [h2]
    ring
  · have h2 : exp (2 * (a * ξ)) = exp (a * ξ) * exp (a * ξ) := by
      rw [← Real.exp_add]; ring_nf
    have hprof : sharpProfile p K D ξ = K * (1 - exp (a * ξ)) := rfl
    rw [hprof, h2]
    have hKne : K ≠ 0 := hK.ne'
    have key : D * a ^ 2 = p / 2 := by rw [ha2]; field_simp
    have hfrac : 1 - K * (1 - exp (a * ξ)) / K = exp (a * ξ) := by field_simp; ring
    have hdiv : D / K * -(K ^ 2 * a ^ 2 * (exp (a * ξ) - 2 * (exp (a * ξ) * exp (a * ξ)))) =
        -(D * K * a ^ 2 * (exp (a * ξ) - 2 * (exp (a * ξ) * exp (a * ξ)))) := by
      field_simp
    rw [hfrac, hdiv]
    linear_combination (-(K * (exp (a * ξ) - 2 * (exp (a * ξ) * exp (a * ξ))))) * key
      + (-(K * exp (a * ξ))) * hca

end Domains.Biology.CancerGenomics.OncolyticVirusSpread
