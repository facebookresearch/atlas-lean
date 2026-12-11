/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import Domains.Biology.Ecology.RosenzweigMacArthur
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.RCLike.Sqrt
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The capacity–predation number and the Rosenzweig–MacArthur stability switch

In Feng and Li's nondimensional coordinates the carrying capacity and half-saturation enter
only through their ratio `H`. We differentiate the vector field, rather than assume its
linearization. In particular the trace is `r (1 - 2 u* - H)`, not `1 - 2 u* - H`.
The trace crosses zero transversely at the vertex of the prey nullcline. The local results
concern solutions of the nonlinear system as well as its spectrum.

Reference: Z. C. Feng and Y. C. Li, *A resolution of the paradox of enrichment*,
<https://arxiv.org/abs/1104.4355v2>, §§2–4, 7.3; published in *International Journal of
Bifurcation and Chaos* 25 (2015), 1550094, <https://doi.org/10.1142/S0218127415500947>.
-/

@[expose] public section

noncomputable section

open Matrix Filter Topology
open MathlibExt.Biology.Dynamics.PlanarStability
open MathlibExt.Analysis.ODE

namespace Domains.Biology.PopulationDynamics.RosenzweigMacArthur

/-- For real half-saturation `h` and carrying capacity `b`, the capacity–predation number is
`H = h/b` (zero at `b = 0` by convention; biologically both parameters are positive).

Hypotheses: `h,b ∈ ℝ`; no sign restrictions.
Sources: Feng and Li, arXiv:1104.4355v2, (2.5). -/
def capacityPredation (h b : ℝ) : ℝ := h / b

/-- For real `H, r, k` and `x = (u,v)`, the dimensionless field is
`(u(1-u) - u v/(u+H), k (u/(u+H)-r) v)`. A quotient with zero denominator is zero.

Hypotheses: `H,r,k ∈ ℝ`, and `x` is any real two-coordinate state.
Sources: Feng and Li, arXiv:1104.4355v2, (4.1)–(4.2). -/
def field (H r k : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * (1 - x 0) - x 0 / (x 0 + H) * x 1, k * (x 0 / (x 0 + H) - r) * x 1]

/-- For the positive dimensional model parameters and nonnegative prey density `U` (arbitrary
predator density `V`), the velocity in `u=U/b`, `v=Vγ/(αb)`, `t=αT` is `field H r k`,
with `H=h/b`, `r=μ/(κγ)`, `k=κγ/α`. In the dimensional model's notation `α=p.γ`, `b=p.K`,
`h=p.a`, `γ=p.m/p.y`, `κ=p.y`, and `μ=p.D₀`.

Hypotheses: All six dimensional parameters are positive, `U ≥ 0`, and `V ∈ ℝ`.
Sources: Feng and Li, arXiv:1104.4355v2, (2.5), (3.1)–(3.2), (4.1)–(4.2). -/
theorem rescale_field (p : Ecology.RosenzweigMacArthur.Params) {U : ℝ} (hU : 0 ≤ U) (V : ℝ) :
    field (capacityPredation p.a p.K) (p.D₀ / p.m) (p.m / p.γ)
        ![U / p.K, V * p.m / (p.y * p.γ * p.K)] =
      ![(p.field (U, V)).1 / (p.K * p.γ), (p.field (U, V)).2 * p.m / (p.y * p.γ ^ 2 * p.K)] := by
  have ha := p.a_pos
  have hK := p.K_pos
  have hm := p.m_pos
  have hy := p.y_pos
  have hα := p.γ_pos
  have h1 : 0 < p.a + U := by linarith
  have h2 : 0 < U + p.a := by linarith
  funext i
  fin_cases i <;> simp [field, capacityPredation, Ecology.RosenzweigMacArthur.Params.field,
    ← add_div] <;> field_simp <;> ring

/-- For any real `H, r`, the coexistence prey coordinate is `u* = r H/(1-r)`
(the total quotient is zero at `r=1`).

Hypotheses: `H,r ∈ ℝ`; no sign restrictions.
Sources: Feng and Li, arXiv:1104.4355v2, (4.3). -/
def preyStar (H r : ℝ) : ℝ := r * H / (1 - r)

/-- For real `H, r`, the candidate coexistence point is `(u*, (1-u*)(u*+H))`, where
`u*=rH/(1-r)`. The definition does not assert that the two coordinates are positive.

Hypotheses: `H,r ∈ ℝ`; no sign restrictions.
Sources: Feng and Li, arXiv:1104.4355v2, (4.3). -/
def coexistence (H r : ℝ) : Fin 2 → ℝ :=
  ![preyStar H r, (1 - preyStar H r) * (preyStar H r + H)]

/-- For real `r`, the critical value is `Hc = (1-r)/(1+r)`, with the quotient zero at `r=-1`.

Hypotheses: `r ∈ ℝ`; no sign restrictions.
Sources: Feng and Li, arXiv:1104.4355v2, (4.5), (7.6). -/
def hopfThreshold (r : ℝ) : ℝ := (1 - r) / (1 + r)

private theorem balance {H r : ℝ} (hr : r < 1) :
    r * (preyStar H r + H) = preyStar H r := by
  unfold preyStar
  field_simp [(sub_pos.mpr hr).ne']
  ring

private theorem prey_pos {H r : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1) :
    0 < preyStar H r := div_pos (mul_pos hr hH) (sub_pos.mpr hr')

private theorem prey_lt_one {H r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    preyStar H r < 1 ↔ H < (1 - r) / r := by
  rw [preyStar, div_lt_iff₀ (sub_pos.mpr hr'), lt_div_iff₀ hr]
  simp [mul_comm]

/-- For `H > 0` and `0 < r < 1`, both coordinates of the coexistence point are positive
exactly when `H < (1-r)/r`; equality is the collision with the prey-only equilibrium.

Hypotheses: `H > 0` and `0 < r < 1`.
Sources: Feng and Li, arXiv:1104.4355v2, §4, (4.3); the strict equivalence is derived here. -/
theorem coexistence_pos_iff {H r : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1) :
    (0 < coexistence H r 0 ∧ 0 < coexistence H r 1) ↔ H < (1 - r) / r := by
  have hu := prey_pos hH hr hr'
  change (0 < preyStar H r ∧ 0 < (1 - preyStar H r) * (preyStar H r + H)) ↔ _
  rw [and_iff_right hu, mul_pos_iff_of_pos_right (add_pos hu hH), sub_pos, prey_lt_one hr hr']

private theorem field_star {H r k : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1) :
    field H r k (coexistence H r) = 0 := by
  have hd := (add_pos (prey_pos hH hr hr') hH).ne'
  have hq : preyStar H r / (preyStar H r + H) = r := (div_eq_iff hd).2 (balance hr').symm
  funext i
  fin_cases i <;> simp [field, coexistence, hq]
  linear_combination - (1 - preyStar H r) * balance (H := H) hr'

/-- For `H,k > 0`, `0 < r < 1`, and a state with nonnegative prey density, the zeros of the
field are exactly the origin, the prey-only state, and the point `(u*, (1-u*)(u*+H))`.
The last point can have nonpositive predator density outside the coexistence regime.

Hypotheses: `H,k > 0`, `0 < r < 1`, and `x₀ ≥ 0`.
Sources: Feng and Li, arXiv:1104.4355v2, §4, (4.1)–(4.3); exhaustiveness derived here. -/
theorem equilibrium_iff {H r k : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1) (hk : 0 < k)
    {x : Fin 2 → ℝ} (hu : 0 ≤ x 0) : field H r k x = 0 ↔
    x = ![0, 0] ∨ x = ![1, 0] ∨ x = coexistence H r := by
  constructor
  · intro hf
    have h₀ := congrFun hf 0
    have h₁ := congrFun hf 1
    change x 0 * (1 - x 0) - x 0 / (x 0 + H) * x 1 = 0 at h₀
    change k * (x 0 / (x 0 + H) - r) * x 1 = 0 at h₁
    rcases mul_eq_zero.mp h₁ with hq | hv
    · have h := sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left hk.ne')
      have hd : 0 < x 0 + H := add_pos_of_nonneg_of_pos hu hH
      have he := (div_eq_iff hd.ne').mp h
      have hx : x 0 = preyStar H r := (eq_div_iff (sub_pos.mpr hr').ne').2 (by nlinarith)
      have hv : x 1 = (1 - x 0) * (x 0 + H) := by
        rw [h] at h₀
        apply mul_left_cancel₀ hr.ne'
        calc r * x 1 = x 0 * (1 - x 0) := by linarith
             _ = r * ((1 - x 0) * (x 0 + H)) := by
               linear_combination (1 - x 0) * he
      right; right
      funext i
      fin_cases i <;> simp [coexistence, hv, hx]
    · rw [hv, mul_zero, sub_zero] at h₀
      rcases mul_eq_zero.mp h₀ with h | h
      · left; funext i; fin_cases i <;> simp [h, hv]
      · right; left
        have h' : x 0 = 1 := (sub_eq_zero.mp h).symm
        funext i; fin_cases i <;> simp [h', hv]
  · rintro (rfl | rfl | rfl)
    · funext i; fin_cases i <;> simp [field]
    · funext i; fin_cases i <;> simp [field]
    · exact field_star hH hr hr'

/-- There is exactly one strictly positive equilibrium if and only if `H < (1-r)/r`.

Hypotheses: `H > 0`, `0 < r < 1`, and `k > 0`.
Sources: Feng and Li, arXiv:1104.4355v2, §4, (4.3); uniqueness derived from (4.1)–(4.2). -/
theorem unique_coexistence_iff {H r k : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1)
    (hk : 0 < k) : (∃! x : Fin 2 → ℝ, (0 < x 0 ∧ 0 < x 1) ∧ field H r k x = 0) ↔
      H < (1 - r) / r := by
  have classify {x : Fin 2 → ℝ} (hx : 0 < x 0 ∧ 0 < x 1) (he : field H r k x = 0) :
      x = coexistence H r := by
    rcases (equilibrium_iff hH hr hr' hk hx.1.le).1 he with h | h | h
    · have := hx.2; simp [h] at this
    · have := hx.2; simp [h] at this
    · exact h
  constructor
  · rintro ⟨x, ⟨hx, he⟩, _⟩
    exact (coexistence_pos_iff hH hr hr').1 (classify hx he ▸ hx)
  · intro hc
    exact ⟨coexistence H r, ⟨(coexistence_pos_iff hH hr hr').2 hc, field_star hH hr hr'⟩,
      fun _ hx => classify hx.1 hx.2⟩

/-- For real `H,r,k` and state `(u,v)`, put `q=u/(u+H)` and `d=H/(u+H)²`. The matrix is
`[[1-2u-dv,-q],[kdv,k(q-r)]]`; a quotient by zero is zero. It is the derivative where `u+H ≠ 0`.

Hypotheses: `H,r,k ∈ ℝ` and `x=(u,v) ∈ ℝ²`.
Sources: Feng and Li, arXiv:1104.4355v2, (4.1)–(4.2), (7.1)–(7.2), differentiated here. -/
def jacobian (H r k : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let q := x 0 / (x 0 + H)
  let d := H / (x 0 + H) ^ 2
  !![1 - 2 * x 0 - d * x 1, -q; k * d * x 1, k * (q - r)]

/-- For real `H,r,k` and any state with `u+H ≠ 0`, the Fréchet derivative of the dimensionless
vector field acts by the displayed Jacobian matrix.

Hypotheses: `H,r,k ∈ ℝ`, `x=(u,v) ∈ ℝ²`, and `u+H ≠ 0`.
Sources: Feng and Li, arXiv:1104.4355v2, (4.1)–(4.2); derivative proved here. -/
theorem hasFDerivAt_field (H r k : ℝ) (x : Fin 2 → ℝ) (hd : x 0 + H ≠ 0) :
    HasFDerivAt (field H r k) (LinearMap.toContinuousLinearMap (toLin' (jacobian H r k x))) x := by
  have hu := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have hv := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  have hdq : HasDerivAt (fun u : ℝ => u / (u + H)) (H / (x 0 + H) ^ 2) (x 0) := by
    apply ((hasDerivAt_id (x 0)).fun_div ((hasDerivAt_id (x 0)).add_const H) hd).congr_deriv
    simp
  have hq := hdq.comp_hasFDerivAt x hu
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · apply ((hu.mul (hu.const_sub 1)).sub (hq.mul hv)).congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    change _ = (jacobian H r k x *ᵥ w) 0
    rw [mulVec, dotProduct, Fin.sum_univ_two]
    change x 0 * (-(w 0)) + (1 - x 0) * w 0 -
        (x 0 / (x 0 + H) * w 1 + x 1 * (H / (x 0 + H) ^ 2 * w 0)) =
      (1 - 2 * x 0 - H / (x 0 + H) ^ 2 * x 1) * w 0 + -(x 0 / (x 0 + H)) * w 1
    ring
  · apply (((hq.sub_const r).const_mul k).mul hv).congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    change _ = (jacobian H r k x *ᵥ w) 1
    rw [mulVec, dotProduct, Fin.sum_univ_two]
    change k * (x 0 / (x 0 + H) - r) * w 1 + x 1 * (k * (H / (x 0 + H) ^ 2 * w 0)) =
      k * (H / (x 0 + H) ^ 2) * x 1 * w 0 + k * (x 0 / (x 0 + H) - r) * w 1
    ring

/-- For `H,k,r > 0` the origin is a linear saddle. The prey-only equilibrium is a stable node
if `1/r-1 < H`, a saddle if `H < 1/r-1`, and degenerate at equality.

Hypotheses: `H,r,k > 0`.
Sources: Feng and Li, arXiv:1104.4355v2, §4 preceding (4.3); equality derived here. -/
theorem boundary_types {H r k : ℝ} (hH : 0 < H) (hr : 0 < r) (hk : 0 < k) :
    let J₀ := jacobian H r k ![0, 0]
    let J₁ := jacobian H r k ![1, 0]
    linearType J₀.trace J₀.det = .saddle ∧
      (1 / r - 1 < H → linearType J₁.trace J₁.det = .stableNode) ∧
      (H < 1 / r - 1 → linearType J₁.trace J₁.det = .saddle) ∧
      (H = 1 / r - 1 → linearType J₁.trace J₁.det = .degenerate) := by
  dsimp only
  have h₀ := linearType_of_triangular (M := jacobian H r k ![0, 0]) (Or.inr (by simp [jacobian]))
  have h₁ := linearType_of_triangular (M := jacobian H r k ![1, 0]) (Or.inr (by simp [jacobian]))
  have ha : 0 < 1 + H := by linarith
  refine ⟨h₀.2.2.1 (by simpa [jacobian] using neg_neg_of_pos (mul_pos hk hr)), ?_, ?_, ?_⟩
  · intro h
    apply h₁.1 (by norm_num [jacobian])
    change k * (1 / (1 + H) - r) < 0
    apply mul_neg_of_pos_of_neg hk
    rw [sub_neg, div_lt_iff₀ ha]
    have := (div_lt_iff₀ hr).mp (show 1 / r < H + 1 by linarith)
    nlinarith
  · intro h
    apply h₁.2.2.1
    have hs : 0 < 1 / (1 + H) - r := by
      rw [sub_pos, lt_div_iff₀ ha]
      have := (lt_div_iff₀ hr).mp (show H + 1 < 1 / r by linarith)
      nlinarith
    apply mul_neg_of_neg_of_pos (by norm_num [jacobian])
    exact mul_pos hk hs
  · intro h
    apply h₁.2.2.2
    have hs : 1 / (1 + H) = r := (div_eq_iff ha.ne').2 (by
      have := (div_eq_iff hr.ne').mp (show 1 / r = H + 1 by linarith)
      nlinarith)
    change (1 - 2 * 1 - H / (1 + H) ^ 2 * 0) * (k * (1 / (1 + H) - r)) = 0
    rw [hs]; ring

private theorem jacobian_star {H r k : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1) :
    jacobian H r k (coexistence H r) =
      !![r * (1 - 2 * preyStar H r - H), -r; k * (1 - r) * (1 - preyStar H r), 0] := by
  have hp := prey_pos hH hr hr'
  have hd := (add_pos hp hH).ne'
  have hq := (div_eq_iff hd).2 (balance (H := H) hr').symm
  have hd' : H / (preyStar H r + H) = 1 - r :=
    (div_eq_iff hd).2 (by linarith [balance (H := H) hr'])
  have hc : H / (preyStar H r + H) ^ 2 * ((1 - preyStar H r) * (preyStar H r + H)) =
      (1 - r) * (1 - preyStar H r) := by rw [← hd']; field_simp
  let u := preyStar H r
  ext i j
  fin_cases i <;> fin_cases j
  · change 1 - 2 * u - H / (u + H) ^ 2 * ((1 - u) * (u + H)) = r * (1 - 2 * u - H)
    rw [hc]
    nlinarith [balance (H := H) hr']
  · exact congrArg Neg.neg hq
  · change k * (H / (u + H) ^ 2) * ((1 - u) * (u + H)) = k * (1 - r) * (1 - u)
    rw [mul_assoc, hc, mul_assoc]
  · change k * (u / (u + H) - r) = 0
    rw [hq, sub_self, mul_zero]

/-- For `H>0` and `0<r<1`, the true Jacobian at coexistence has trace `r(1-2u*-H)` and
determinant `kr(1-r)(1-u*)`, with no sign assumption on `k` needed for the identities.

Hypotheses: `H > 0`, `0 < r < 1`, and `k ∈ ℝ`.
Sources: Feng and Li, arXiv:1104.4355v2, displayed linearization after (4.3) and (7.5) at zero
spatial frequency; the factor `r` follows from `u*/(u*+H)=r`. -/
theorem trace_det_coexistence {H r k : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1) :
    let J := jacobian H r k (coexistence H r)
    J.trace = r * (1 - 2 * preyStar H r - H) ∧ J.det = k * r * (1 - r) * (1 - preyStar H r) := by
  dsimp only
  rw [jacobian_star hH hr hr']
  simp [trace_fin_two, det_fin_two]
  ring

private theorem trace_factor {H r k : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1) :
    (jacobian H r k (coexistence H r)).trace =
      r * (1 + r) / (1 - r) * (hopfThreshold r - H) := by
  rw [(trace_det_coexistence hH hr hr').1, preyStar, hopfThreshold]
  field_simp [(sub_pos.mpr hr').ne', (show 0 < 1 + r by linarith).ne']
  ring

/-- For `0<r<1`, `k>0`, and `0<H<(1-r)/r`, the coexistence determinant is positive.
Its Jacobian is Hurwitz exactly when `Hc<H`, and every eigenvalue has positive real part when
`H<Hc`. Here `Hc=(1-r)/(1+r)` and the nullcline vertex is reached exactly at `H=Hc`.

Hypotheses: `0 < r < 1`, `k > 0`, and `0 < H < (1-r)/r`.
Sources: Feng and Li, arXiv:1104.4355v2, §4, (4.3)–(4.5); matrix tests derived here. -/
theorem enrichment_switch {H r k : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1) (hk : 0 < k)
    (hco : H < (1 - r) / r) :
    let J := jacobian H r k (coexistence H r)
    0 < J.det ∧ (J.IsHurwitz ↔ hopfThreshold r < H) ∧
      (H < hopfThreshold r → ∀ z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), 0 < z.re) ∧
      (preyStar H r = (1 - H) / 2 ↔ H = hopfThreshold r) := by
  dsimp only
  have hD := (trace_det_coexistence (k := k) hH hr hr').2
  have hT := trace_factor (k := k) hH hr hr'
  have hcoef : 0 < r * (1 + r) / (1 - r) := by apply div_pos _ (sub_pos.mpr hr'); positivity
  have hd : 0 < (jacobian H r k (coexistence H r)).det := by
    rw [hD]; exact mul_pos (mul_pos (mul_pos hk hr) (sub_pos.mpr hr'))
      (sub_pos.mpr ((prey_lt_one hr hr').2 hco))
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [isHurwitz_iff_trace_neg_and_det_pos, and_iff_left hd, hT]
    simp [mul_neg_iff, hcoef, hcoef.not_gt]
  · intro h z hz
    exact ((mem_spectrum_iff_isCharRoot _ _).1 hz).re_pos (hT ▸ mul_pos hcoef (sub_pos.mpr h)) hd
  · have h := (trace_det_coexistence (k := k) hH hr hr').1.symm.trans hT
    constructor
    · intro hv
      have hz : r * (1 - 2 * preyStar H r - H) = 0 := by rw [hv]; ring
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (h.symm.trans hz)).resolve_left hcoef.ne')).symm
    · intro he
      rw [← he, sub_self, mul_zero] at h
      have := (mul_eq_zero.mp h).resolve_left hr.ne'
      linarith

/-- For `0<r<1` and `k>0`, at `Hc=(1-r)/(1+r)` the determinant is positive, every complex
eigenvalue is nonzero and purely imaginary, and the trace as a function of `H` has derivative
`-r(1+r)/(1-r)`, strictly negative. This is the transverse spectral crossing.

Hypotheses: `0 < r < 1` and `k > 0`.
Sources: Feng and Li, arXiv:1104.4355v2, (4.5), (7.5)–(7.6); transversality derived here. -/
theorem hopf_crossing {r k : ℝ} (hr : 0 < r) (hr' : r < 1) (hk : 0 < k) :
    let c := hopfThreshold r
    let J := jacobian c r k (coexistence c r)
    0 < J.det ∧ J.trace = 0 ∧
      (∀ z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), z.re = 0 ∧ z.im ≠ 0) ∧
      HasDerivAt (fun H => (jacobian H r k (coexistence H r)).trace) (-(r * (1 + r) / (1 - r))) c ∧
      -(r * (1 + r) / (1 - r)) < 0 := by
  dsimp only
  have hp : 0 < 1 + r := by linarith
  have hc : 0 < hopfThreshold r := div_pos (sub_pos.mpr hr') hp
  have hc' : hopfThreshold r < (1 - r) / r :=
    div_lt_div_of_pos_left (sub_pos.mpr hr') hr (by linarith)
  have hd := (enrichment_switch hc hr hr' hk hc').1
  have ht := trace_factor (k := k) hc hr hr'
  rw [sub_self, mul_zero] at ht
  refine ⟨hd, ht, fun z hz => ?_, ?_, neg_neg_of_pos (div_pos (mul_pos hr hp) (sub_pos.mpr hr'))⟩
  · have h := (mem_spectrum_iff_isCharRoot _ _).1 hz
    exact ⟨h.re_eq_zero ht hd, h.im_ne_zero (by rw [ht]; nlinarith)⟩
  · have h := (((hasDerivAt_id (hopfThreshold r)).const_sub (hopfThreshold r)).const_mul
      (r * (1 + r) / (1 - r)))
    apply (show HasDerivAt (fun H : ℝ => r * (1 + r) / (1 - r) * (hopfThreshold r - H))
      (-(r * (1 + r) / (1 - r))) (hopfThreshold r) by simpa using h).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hc] with H hH using trace_factor (k := k) hH hr hr'

/-- For positive `h,b` and `0<r<1`, `h/b<Hc` exactly when `b>h(1+r)/(1-r)`.
Increasing `b` and decreasing `h` strictly decrease the same capacity–predation number.

Hypotheses: `h,b > 0` and `0 < r < 1`.
Sources: Feng and Li, arXiv:1104.4355v2, (2.5), §4 after (4.5); capacity threshold derived here. -/
theorem enrichment_iff {h b r : ℝ} (hh : 0 < h) (hb : 0 < b) (hr : 0 < r) (hr' : r < 1) :
    (capacityPredation h b < hopfThreshold r ↔ h * (1 + r) / (1 - r) < b) ∧
      (∀ b' > b, capacityPredation h b' < capacityPredation h b) ∧
      ∀ h' < h, capacityPredation h' b < capacityPredation h b := by
  refine ⟨?_, fun _ hb' => div_lt_div_of_pos_left hh hb hb',
    fun _ hh' => div_lt_div_of_pos_right hh' hb⟩
  rw [capacityPredation, hopfThreshold, div_lt_div_iff₀ hb (by linarith),
    div_lt_iff₀ (sub_pos.mpr hr')]
  constructor <;> intro h' <;> nlinarith

/-- For `H>0`, `0<r<1` and real `k`, the two complex eigenvalues at the coexistence candidate
are `r(A±√(A²-B))`, where `A=(1-2u*-H)/2` and `B=kH(1-u*)/u*`.

Hypotheses: `H > 0`, `0 < r < 1`, `k ∈ ℝ`, and `z ∈ ℂ`.
Sources: Feng and Li, arXiv:1104.4355v2, the linearization following (4.3) and (7.5) at zero
spatial frequency. The factor `r` in the roots is derived here from that linearization. -/
theorem eigenvalues_coexistence {H r k : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1) (z : ℂ) :
    let u := preyStar H r
    let A : ℂ := ((1 - 2 * u - H) / 2 : ℝ)
    let B : ℂ := (k * H * (1 - u) / u : ℝ)
    z ∈ spectrum ℂ ((jacobian H r k (coexistence H r)).map (algebraMap ℝ ℂ)) ↔
      z = r * (A + Complex.sqrt (A ^ 2 - B)) ∨ z = r * (A - Complex.sqrt (A ^ 2 - B)) := by
  let u := preyStar H r
  let a := (1 - 2 * u - H) / 2
  let b := k * H * (1 - u) / u
  have hu : 0 < u := prey_pos hH hr hr'
  have hru : (1 - r) * u = r * H := by dsimp [u, preyStar]; field_simp [(sub_pos.mpr hr').ne']
  obtain ⟨ht, hd⟩ := trace_det_coexistence (k := k) hH hr hr'
  have hta : (jacobian H r k (coexistence H r)).trace = 2 * r * a := by rw [ht]; dsimp [a, u]; ring
  have hdb : (jacobian H r k (coexistence H r)).det = r ^ 2 * b := by
    rw [hd]; change k * r * (1 - r) * (1 - u) = r ^ 2 * (k * H * (1 - u) / u)
    calc
      _ = k * r * (1 - u) * ((1 - r) * u) / u := by field_simp [hu.ne']
      _ = _ := by rw [hru]; ring
  let w := Complex.sqrt ((a : ℂ) ^ 2 - b)
  have hw : w ^ 2 = (a : ℂ) ^ 2 - b := by
    dsimp only [w, Complex.sqrt]
    rw [← Complex.cpow_mul_nat]
    norm_num
  change _ ↔ z = r * ((a : ℂ) + w) ∨ z = r * ((a : ℂ) - w)
  rw [mem_spectrum_iff_isCharRoot, IsCharRoot, hta, hdb]
  push_cast
  have hfac : (z - r * ((a : ℂ) + w)) * (z - r * ((a : ℂ) - w)) =
      z ^ 2 - 2 * r * a * z + (r:ℂ) ^ 2 * b := by linear_combination - (r:ℂ) ^ 2 * hw
  rw [← hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private theorem smooth_field {H r k : ℝ} {x : Fin 2 → ℝ} (hd : x 0 + H ≠ 0) :
    ContDiffAt ℝ 1 (field H r k) x := by
  apply contDiffAt_pi.2
  intro i
  fin_cases i
  · change ContDiffAt ℝ 1 (fun z : Fin 2 → ℝ =>
      z 0 * (1 - z 0) - z 0 / (z 0 + H) * z 1) x
    fun_prop (disch := assumption)
  · change ContDiffAt ℝ 1 (fun z : Fin 2 → ℝ => k * (z 0 / (z 0 + H) - r) * z 1) x
    fun_prop (disch := assumption)

private theorem stable_of_matrix {F : (Fin 2 → ℝ) → Fin 2 → ℝ} {e : Fin 2 → ℝ}
    {J : Matrix (Fin 2) (Fin 2) ℝ} (h0 : F e = 0)
    (hD : HasFDerivAt F (LinearMap.toContinuousLinearMap (toLin' J)) e)
    (hJ : J.IsHurwitz) (hC : ContDiffAt ℝ 1 F e) :
    IsLocallyExponentiallyStable F e ∧
      ∃ δ > 0, ∀ y, ‖y - e‖ < δ → ∃ x, x 0 = y ∧ IsForwardSolution F x := by
  obtain ⟨δ, C, α, hδ, hC', hα, h⟩ :=
    LinearizedStability.exists_solution_and_decay_of_contDiffAt h0 hD hJ hC
  exact ⟨⟨δ, C, α, hδ, hC', hα, fun x hx hx₀ => (h _ hx₀).2 x hx rfl⟩,
    δ, hδ, fun y hy => (h y hy).1⟩

/-- For `0<r<1`, `k>0` and `Hc<H<(1-r)/r`, coexistence is locally exponentially stable:
all forward solutions starting sufficiently near it decay exponentially to it, and a forward
solution exists for every sufficiently near initial condition.

Hypotheses: `0 < r < 1`, `k > 0`, and `(1-r)/(1+r) < H < (1-r)/r`.
Sources: Feng and Li, arXiv:1104.4355v2, §4; nonlinear exponential estimate and local existence
derived here by Lyapunov's indirect method. -/
theorem stable_coexistence {H r k : ℝ} (hr : 0 < r) (hr' : r < 1) (hk : 0 < k)
    (h : hopfThreshold r < H) (hco : H < (1 - r) / r) :
    IsLocallyExponentiallyStable (field H r k) (coexistence H r) ∧
      ∃ δ > 0, ∀ y, ‖y - coexistence H r‖ < δ →
        ∃ x, x 0 = y ∧ IsForwardSolution (field H r k) x := by
  have hH : 0 < H := lt_trans (div_pos (sub_pos.mpr hr') (by linarith : 0 < 1 + r)) h
  have hd : coexistence H r 0 + H ≠ 0 := (add_pos (prey_pos hH hr hr') hH).ne'
  exact stable_of_matrix (field_star hH hr hr') (hasFDerivAt_field _ _ _ _ hd)
    ((enrichment_switch hH hr hr' hk hco).2.1.2 h) (smooth_field hd)

/-- For `0<r<1`, `k>0` and `0<H<Hc`, coexistence is a nonlinear repeller: the reversed
field has exponentially attracting coexistence, and every sufficiently near initial
condition has a forward solution for that reversed field.

Hypotheses: `0 < r < 1`, `k > 0`, and `0 < H < (1-r)/(1+r)`.
Sources: Feng and Li, arXiv:1104.4355v2, §4 and proof of Theorem 6.1; reverse-time exponential
estimate derived here by Lyapunov's indirect method. -/
theorem repelling_coexistence {H r k : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1)
    (hk : 0 < k) (h : H < hopfThreshold r) :
    IsLocallyExponentiallyStable (-(field H r k)) (coexistence H r) ∧
      ∃ δ > 0, ∀ y, ‖y - coexistence H r‖ < δ →
        ∃ x, x 0 = y ∧ IsForwardSolution (-(field H r k)) x := by
  have hco : H < (1 - r) / r := h.trans (div_lt_div_of_pos_left (sub_pos.mpr hr') hr (by linarith))
  have hd : coexistence H r 0 + H ≠ 0 := (add_pos (prey_pos hH hr hr') hH).ne'
  let J := jacobian H r k (coexistence H r)
  have htr : 0 < J.trace := by
    rw [show J.trace = _ from trace_factor (k := k) hH hr hr']
    exact mul_pos (div_pos (mul_pos hr (by linarith)) (sub_pos.mpr hr')) (sub_pos.mpr h)
  have hdet := (enrichment_switch hH hr hr' hk hco).1
  apply stable_of_matrix (J := -J) (by simp [field_star hH hr hr']) _ _ (smooth_field hd).neg
  · exact (hasFDerivAt_field H r k _ hd).neg.congr_fderiv (ContinuousLinearMap.ext fun v => by
      simp [J, toLin'_apply])
  · apply (isHurwitz_iff_trace_neg_and_det_pos _).2
    exact ⟨by simpa using htr, by simpa [J, Matrix.det_neg] using hdet⟩

/-- Below the threshold the nonlinear system is unstable in forward time: some fixed `ε > 0`
is reached by a solution segment starting within any prescribed `δ > 0` of coexistence.

Hypotheses: `H > 0`, `0 < r < 1`, `k > 0`, and `H < (1-r)/(1+r)`.
Sources: Feng and Li, arXiv:1104.4355v2, §4, (4.5); derived here by reversing an attracting
trajectory of the negative field. -/
theorem unstable_coexistence {H r k : ℝ} (hH : 0 < H) (hr : 0 < r) (hr' : r < 1)
    (hk : 0 < k) (h : H < hopfThreshold r) :
    ∃ ε > 0, ∀ δ > 0, ∃ T ≥ 0, ∃ x : ℝ → Fin 2 → ℝ,
      ‖x 0 - coexistence H r‖ < δ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field H r k (x t)) t) ∧
        ε ≤ ‖x T - coexistence H r‖ := by
  let e := coexistence H r
  obtain ⟨⟨ρ, C, α, hρ, _, hα, decay⟩, η, hη, existsSol⟩ :=
    repelling_coexistence hH hr hr' hk h
  let d := min ρ η / 2
  have hmin := lt_min hρ hη
  have hd : 0 < d := half_pos hmin
  let q : Fin 2 → ℝ := e + fun _ => d
  have hq : ‖q - e‖ = d := by simp [q, Real.norm_eq_abs, abs_of_pos hd]
  have hdρ : d < ρ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hdη : d < η := (half_lt_self hmin).trans_le (min_le_right _ _)
  obtain ⟨y, hy, hsol⟩ := existsSol q (hq ▸ hdη)
  have hstart : ‖y 0 - e‖ = d := hy ▸ hq
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-(α * t)) * d) atTop (𝓝 0) := by
    have hpos : Tendsto (fun t : ℝ => α * t) atTop atTop := tendsto_id.const_mul_atTop hα
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpos)).const_mul C
      |>.mul_const d)
  refine ⟨d, hd, fun δ hδ => ?_⟩
  obtain ⟨T, hT, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually_lt_const hδ)).exists
  refine ⟨T, hT, fun t => y (T - t), ?_, ?_, ?_⟩
  · have hle := decay y hsol (hstart ▸ hdρ) T hT
    rw [hstart] at hle
    simpa using hle.trans_lt hsmall
  · intro t ht
    have hrev : HasDerivAt (fun s : ℝ => T - s) (-1) t := (hasDerivAt_id t).const_sub T
    simpa [Function.comp_def] using (hsol (T - t) (sub_nonneg.mpr ht.2)).scomp t hrev
  · simpa [e] using hstart.ge

end Domains.Biology.PopulationDynamics.RosenzweigMacArthur

end
