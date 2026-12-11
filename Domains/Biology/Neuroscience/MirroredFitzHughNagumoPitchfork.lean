/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.Dynamics.SquaredOffset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The pitchfork point of the mirrored FitzHugh–Nagumo model

At the critical current the fast nullcline crosses itself at `(-1, 0)`. The recovery
nullcline can be made tangent to its positive-slope branch. Eliminating recovery gives an
exact scalar equilibrium equation; it need not agree to cubic order with the fast field
restricted to the tangent line of the center manifold. We compute the pitchfork recognition
derivatives of the former, and give a polynomial identity for the latter separately.

## Reference

A. Franci, G. Drion and R. Sepulchre, *An organizing center in a planar model of neuronal
excitability*, SIAM J. Appl. Dyn. Syst. 11 (2012), 1698–1722, §§2–3,
https://doi.org/10.1137/120875016.
-/

@[expose] public section

noncomputable section

namespace MirroredFitzHughNagumo

/-- The Boltzmann activation at real voltage `s` is `2 / (1 + exp (-5*s))`.

Sources: Franci, Drion and Sepulchre, §2, Eq. (2), https://doi.org/10.1137/120875016. -/
def activation (s : ℝ) : ℝ := 2 * Real.sigmoid (5 * s)

/-- At every real voltage `s` the activation `N` has derivative `5 N(s) (1 - N(s)/2)`.

Sources: Derived from Franci, Drion and Sepulchre, §2, Eq. (2),
https://doi.org/10.1137/120875016. -/
theorem hasDerivAt_activation (s : ℝ) :
    HasDerivAt activation (5 * activation s * (1 - activation s / 2)) s := by
  have h := ((Real.hasDerivAt_sigmoid (5 * s)).comp s ((hasDerivAt_id s).const_mul 5)).const_mul 2
  exact h.congr_deriv (by dsimp [activation]; ring)

private theorem slope_pos (s : ℝ) : 0 < deriv activation s := by
  rw [(hasDerivAt_activation s).deriv]
  have h := Real.sigmoid_lt_one (5 * s)
  have hp := Real.sigmoid_pos (5 * s)
  unfold activation
  exact mul_pos (by positivity) (by linarith)

/-- For real half-activation voltage `b`, recovery offset `c`, applied current `I`,
rate `ε`, voltage `V`, and recovery `n`, the field is
`(V - V³/3 - n² + I, ε (N(V-b) + c - n))`, where `N(s)=2/(1+exp(-5s))`.
The physiological rate is positive; this formula also defines the singular limit at `ε=0`.

Sources: Franci, Drion and Sepulchre, §2, Eqs. (1a)–(2), https://doi.org/10.1137/120875016. -/
def field (b c I ε V n : ℝ) : ℝ × ℝ :=
  (V - V ^ 3 / 3 - n ^ 2 + I, ε * (activation (V - b) + c - n))

/-- At any real parameters `b,c,I,ε` and state `(V,n)`, the matrix of partial derivatives
of the two velocity components, with columns ordered as `(V,n)`, has rows
`(1-V², -2n)` and `(ε N′(V-b), -ε)`.

Sources: Derived from Franci, Drion and Sepulchre, §2, Eqs. (1)–(2),
https://doi.org/10.1137/120875016. -/
theorem jacobian_eq (b c I ε V n : ℝ) :
    !![deriv (fun x => (field b c I ε x n).1) V, deriv (fun y => (field b c I ε V y).1) n;
       deriv (fun x => (field b c I ε x n).2) V, deriv (fun y => (field b c I ε V y).2) n] =
    !![1 - V ^ 2, -2 * n; ε * deriv activation (V - b), -ε] := by
  have hv := (((((hasDerivAt_id V).sub (((hasDerivAt_id V).pow 3).div_const 3)).sub_const
    (n ^ 2)).add_const I)).deriv
  have hn := ((((hasDerivAt_id n).pow 2).const_sub (V - V ^ 3 / 3)).add_const I).deriv
  have hx := (((((hasDerivAt_activation (V - b)).comp V ((hasDerivAt_id V).sub_const b)).add_const
    c).sub_const n).const_mul ε).deriv
  have hy := (((hasDerivAt_id n).const_sub (activation (V - b) + c)).const_mul ε).deriv
  ext i j
  fin_cases i <;> fin_cases j
  · exact hv.trans (by dsimp; ring)
  · exact hn.trans (by dsimp; ring)
  · exact hx.trans (by rw [(hasDerivAt_activation _).deriv]; dsimp; ring)
  · exact hy.trans (by change ε * -1 = -ε; ring)

/-- For `ε > 0` and all real `b,c,I,V,n`, the product of the two cross partials is negative
exactly when `0 < n` (competitive) and positive exactly when `n < 0` (cooperative).

Sources: Franci, Drion and Sepulchre, §2, “Competitive and cooperative excitability”,
https://doi.org/10.1137/120875016. -/
theorem cross_partials_sign (b c I ε V n : ℝ) (hε : 0 < ε) :
    let P := deriv (fun y => (field b c I ε V y).1) n * deriv (fun x => (field b c I ε x n).2) V
    (P < 0 ↔ 0 < n) ∧ (0 < P ↔ n < 0) := by
  have h := jacobian_eq b c I ε V n
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  have h₂ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h
  dsimp at h₁ h₂ ⊢
  rw [h₁, h₂]
  have hpos := mul_pos hε (slope_pos (V - b))
  norm_num [mul_neg_iff, mul_pos_iff, hpos, not_lt.mpr hpos.le]

/-- For half-activation voltage `b` and displacement `x=V+1`, the recovery increment is
`N(x-1-b) - N(-1-b)`, measured from the crossing voltage `V=-1`.

Sources: Franci, Drion and Sepulchre, §3, Eq. (5), https://doi.org/10.1137/120875016. -/
def increment (b x : ℝ) : ℝ := activation (x - 1 - b) - activation (-1 - b)

/-- The reduced equilibrium function in shifted voltage `x=V+1`, shifted recovery offset
`d=c+N(-1-b)`, and shifted current `i=I-2/3` is `x²-x³/3-(N(x-1-b)-N(-1-b)+d)²+i`.

Sources: Derived by eliminating `n` from Franci, Drion and Sepulchre, §3, Eq. (5),
https://doi.org/10.1137/120875016. -/
def reduced (b d i x : ℝ) : ℝ := x ^ 2 - x ^ 3 / 3 - (increment b x + d) ^ 2 + i

/-- For all real `b,d,i,x,n` and nonzero `ε`, the field at voltage `x-1`, recovery `n`,
offset `d-N(-1-b)` and current `i+2/3` vanishes exactly when `n=N(x-1-b)-N(-1-b)+d`
and the reduced scalar equilibrium function vanishes. No timescale approximation is involved.

Sources: Derived from Franci, Drion and Sepulchre, §3, Eq. (5),
https://doi.org/10.1137/120875016. -/
theorem equilibrium_iff (b d i ε x n : ℝ) (hε : ε ≠ 0) :
    field b (d - activation (-1 - b)) (i + 2 / 3) ε (x - 1) n = 0 ↔
      n = increment b x + d ∧ reduced b d i x = 0 := by
  change ((_, _) = ((0 : ℝ), (0 : ℝ))) ↔ _
  simp only [Prod.mk.injEq, mul_eq_zero, hε, false_or, reduced, increment]
  constructor
  · rintro ⟨hf, hs⟩
    have he : n = activation (x - 1 - b) - activation (-1 - b) + d := by linarith
    exact ⟨he, by rw [← he]; linarith only [hf]⟩
  · rintro ⟨rfl, hf⟩
    exact ⟨by linarith only [hf], by ring⟩

/-- For all real half-activation voltages `b`, offsets `d`, excess currents `i`, rates `ε`
and coordinates `(v,u)`, let `k=N′(-1-b)>0`, `V=v-1`, `n=k(v-u)+d`. The components in the
coordinates `v=V+1`, `u=v-(n-d)/k` are `A=v²(3-v)/3-n²+i` and
`A-εu-(ε/k)(N(v-1-b)-N(-1-b)-kv)`. This identity retains the constant term even off the
critical parameter slice.

Sources: Derived from the affine change in Franci, Drion and Sepulchre, §3, Lemma 1,
Eqs. (4)–(6), https://doi.org/10.1137/120875016. -/
theorem affine_field (b d i ε v u : ℝ) :
    let k := deriv activation (-1 - b)
    let n := k * (v - u) + d
    let W := field b (d - activation (-1 - b)) (i + 2 / 3) ε (v - 1) n
    let A := v ^ 2 * (3 - v) / 3 - n ^ 2 + i
    (W.1, W.1 - W.2 / k) = (A, A - ε * u - ε / k * (increment b v - k * v)) := by
  have hk := (slope_pos (-1 - b)).ne'
  dsimp [field, increment]
  apply Prod.ext
  · dsimp; ring
  · dsimp
    field_simp [hk]
    ring

/-- For every `b,d` and real `x ≤ 3`, the exact critical-current equilibria in reduced
voltage are the union of the two offset graphs `d = ±x √(1-x/3) - (N(x-1-b)-N(-1-b))`.
The signed factor `x` distinguishes the crossing branches; at `x=0` both offsets are zero.

Sources: Derived from Franci, Drion and Sepulchre, §§2–3, Eqs. (1), (5), Figure 1,
https://doi.org/10.1137/120875016. -/
theorem reduced_zero_iff_branches (b d x : ℝ) (hx : x ≤ 3) :
    reduced b d 0 x = 0 ↔ d = x * Real.sqrt (1 - x / 3) - increment b x ∨
      d = -(x * Real.sqrt (1 - x / 3)) - increment b x := by
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 1 - x / 3)
  have e : reduced b d 0 x = (x * Real.sqrt (1 - x / 3) - (increment b x + d)) *
      (x * Real.sqrt (1 - x / 3) + (increment b x + d)) := by
    unfold reduced
    linear_combination -(x ^ 2) * hs
  rw [e, mul_eq_zero]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- At critical current `2/3` and offset `-N(-1-b)`, the two nullclines intersect at `(-1,0)`
for every real `b` and `ε` (including the singular limit).

Sources: Franci, Drion and Sepulchre, §3, steps 1–2, https://doi.org/10.1137/120875016. -/
theorem field_crossing (b ε : ℝ) : field b (-activation (-1 - b)) (2 / 3) ε (-1) 0 = 0 := by
  norm_num [field, Prod.ext_iff]

/-- The half-activation voltage on the `-1 < b` unit-slope branch is
`-1 + log(4 + √15)/5`. The branch convention selects the positive logarithm.

Sources: Derived from Franci, Drion and Sepulchre, §§2–3, Eq. (2) and the condition
`V⋆ = -1 < V₀` in the pitchfork construction, https://doi.org/10.1137/120875016. -/
def criticalVoltage : ℝ := -1 + Real.log (4 + Real.sqrt 15) / 5

private theorem critical_value : activation (-1 - criticalVoltage) = 1 - Real.sqrt 15 / 5 := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (15 : ℝ))
  have hp : 0 < (4 : ℝ) + Real.sqrt 15 := by positivity
  rw [activation, Real.sigmoid_def,
    show -(5 * (-1 - criticalVoltage)) = Real.log (4 + Real.sqrt 15) by
      unfold criticalVoltage; ring,
    Real.exp_log hp]
  field_simp
  nlinarith

private theorem slope_one : deriv activation (-1 - criticalVoltage) = 1 := by
  rw [(hasDerivAt_activation _).deriv, critical_value]
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (15 : ℝ))]

private theorem analyticAt_increment (b x : ℝ) : AnalyticAt ℝ (increment b) x := by
  change AnalyticAt ℝ (fun t : ℝ => 2 * Real.sigmoid (5 * (t - 1 - b)) - activation (-1 - b)) x
  fun_prop

private theorem critical_slope_derivative :
    HasDerivAt (deriv activation) (Real.sqrt 15) (-1 - criticalVoltage) := by
  have hd := (hasDerivAt_activation (-1 - criticalVoltage)).congr_deriv
    ((hasDerivAt_activation _).deriv.symm.trans slope_one)
  rw [show deriv activation = fun s => 5 * activation s * (1 - activation s / 2) from
    funext fun s => (hasDerivAt_activation s).deriv]
  exact ((hd.const_mul 5).mul ((hd.div_const 2).const_sub 1)).congr_deriv
    (by rw [critical_value]; ring)

private theorem inc_hasDerivAt (b x : ℝ) :
    HasDerivAt (increment b) (deriv activation (x - 1 - b)) x := by
  have h := (((hasDerivAt_activation (x - 1 - b)).comp x
    (((hasDerivAt_id x).sub_const 1).sub_const b)).sub_const (activation (-1 - b)))
  exact h.congr_deriv (by rw [(hasDerivAt_activation _).deriv]; simp)

private theorem inc_second : iteratedDeriv 2 (increment criticalVoltage) 0 = Real.sqrt 15 := by
  have hs : HasDerivAt (deriv activation) (Real.sqrt 15) ((0 : ℝ) - 1 - criticalVoltage) := by
    simpa only [zero_sub] using critical_slope_derivative
  have h := hs.comp 0 (((hasDerivAt_id (0 : ℝ)).sub_const 1).sub_const criticalVoltage)
  rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (increment criticalVoltage) = (fun x => deriv activation (x - 1 - criticalVoltage))
      from funext fun x => (inc_hasDerivAt _ x).deriv]
  simpa only [Function.comp_def, id_eq, mul_one] using! h.deriv

/-- At critical current and tuned recovery offset, the transformed slow component is `-εu`
up to a remainder bounded by a constant times `‖(v,u)‖²` near the origin. This holds for
all real `b,ε`. Here `k=N′(-1-b)>0`, `V=v-1`, `n=k(v-u)`, and `u̇=V̇-ṅ/k`.

Sources: Franci, Drion and Sepulchre, §3, Lemma 1 at `I=I⋆`, `δ₀=0`,
https://doi.org/10.1137/120875016. -/
theorem affine_quadratic_remainder (b ε : ℝ) :
    let k := deriv activation (-1 - b)
    let W := fun z : ℝ × ℝ => field b (-activation (-1 - b)) (2 / 3) ε
      (z.1 - 1) (k * (z.1 - z.2))
    Asymptotics.IsBigO (nhds 0) (fun z => (W z).1 - (W z).2 / k + ε * z.2)
      (fun z : ℝ × ℝ => ‖z‖ ^ 2) := by
  let k := deriv activation (-1 - b)
  let R := fun z : ℝ × ℝ => (z.1 * z.1) * ((3 - z.1) * (3 : ℝ)⁻¹) -
    (k * (z.1 - z.2)) * (k * (z.1 - z.2)) - (ε / k) * (increment b z.1 - k * z.1)
  suffices hR : Asymptotics.IsBigO (nhds 0) R (fun z : ℝ × ℝ => ‖z‖ ^ 2) by
    convert hR using 1
    funext z
    have hz := congrArg Prod.snd (affine_field b 0 0 ε z.1 z.2)
    dsimp only [Prod.snd] at hz ⊢
    simp only [add_zero, zero_sub, zero_add] at hz
    dsimp [R, k]
    linear_combination hz
  have h₀ : R 0 = 0 := by simp [R, increment]
  have ha : AnalyticAt ℝ R 0 := by
    have hX : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1) 0 := analyticAt_fst
    have hY : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2) 0 := analyticAt_snd
    unfold R increment activation
    fun_prop
  have X := hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))
  have Y := hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))
  have Z := (X.sub Y).const_mul k
  have D : HasDerivAt (fun v : ℝ => increment b v - k * v) 0 0 := by
    exact ((inc_hasDerivAt b 0).sub ((hasDerivAt_id (0 : ℝ)).const_mul k)).congr_deriv
      (by simp [k])
  have hD : HasFDerivAt R (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
    have h := ((((X.mul X).mul ((X.const_sub 3).mul_const (3 : ℝ)⁻¹)).sub (Z.mul Z)).sub
      ((D.hasFDerivAt.comp (0 : ℝ × ℝ) X).const_mul (ε / k)))
    simpa [R, Function.comp_def, Pi.mul_def, Pi.sub_def] using! h
  obtain ⟨p, hp⟩ := ha
  have h₁ (z : ℝ × ℝ) : p 1 (fun _ => z) = 0 :=
    DFunLike.congr_fun (hp.hasFDerivAt.unique hD) z
  simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, hp.coeff_zero,
    h₀, h₁] using hp.isBigO_sub_partialSum_pow 2

private theorem fast_jet (m : ℕ) : iteratedDeriv m (fun x : ℝ => x ^ 2 - x ^ 3 / 3) 0 =
      (if m = 2 then (2 : ℕ).factorial else 0 : ℝ) -
        (if m = 3 then (3 : ℕ).factorial else 0 : ℝ) * (3 : ℝ)⁻¹ := by
    simp only [div_eq_mul_inv]
    rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop), iteratedDeriv_mul_const_field,
      iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    norm_cast

/-- At the selected half-activation voltage, the slope of `N` at `-1-b` is one. At critical
current and offset the exact reduced equation `G(d,x)=reduced b d 0 x` satisfies
`G=G_x=G_xx=G_d=0`, `G_xxx = -2-6√15` and `G_xd = -2` at `(d,x)=(0,0)`.
These are the nonzero cubic and mixed derivatives of the pitchfork recognition test.

Sources: Franci, Drion and Sepulchre, §3, Eqs. (5)–(8), https://doi.org/10.1137/120875016.
The exact cubic and mixed derivatives are derived here from (1)–(2), not from the truncation (7). -/
theorem pitchfork_derivatives :
    let b := criticalVoltage
    let G := fun d => reduced b d 0
    deriv activation (-1 - b) = 1 ∧ G 0 0 = 0 ∧ deriv (G 0) 0 = 0 ∧
      iteratedDeriv 2 (G 0) 0 = 0 ∧ iteratedDeriv 3 (G 0) 0 = -2 - 6 * Real.sqrt 15 ∧
      deriv (fun d => G d 0) 0 = 0 ∧ deriv (fun x => deriv (fun d => G d x) 0) 0 = -2 := by
  let f := fun x : ℝ => x ^ 2 - x ^ 3 / 3
  let g := increment criticalVoltage
  have hg : ContDiffAt ℝ 3 g 0 := (analyticAt_increment criticalVoltage 0).contDiffAt
  have hi : g 0 = 0 := by simp [g, increment]
  have hk : deriv g 0 = 1 := by simpa [g, slope_one] using (inc_hasDerivAt criticalVoltage 0).deriv
  have h := SquaredOffset.derivatives_at_zero (f := f) (by dsimp [f]; fun_prop) hg hi
  have hf₁ := fast_jet 1
  norm_num at hf₁
  have hr (d : ℝ) : reduced criticalVoltage d 0 = fun x => f x - (g x + d) ^ 2 := by
    funext x
    exact add_zero _
  dsimp only
  simp_rw [hr]
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨slope_one, by norm_num [f, hi], h₁.trans hf₁, ?_, ?_, h₄, ?_⟩
  · rw [h₂, show iteratedDeriv 2 f 0 = 2 by norm_num [f, fast_jet, Nat.factorial], hk]
    norm_num
  · rw [h₃, show iteratedDeriv 3 f 0 = -2 by norm_num [f, fast_jet, Nat.factorial], hk, inc_second]
    ring
  · rw [h₅, hk]
    norm_num

/-- On the zero-recovery-offset slice, at all real half-activation voltages `b` and excess
currents `i`, the crossing residual is `i`. At critical current, the second state derivative
at the crossing is `2 - 2 N′(-1-b)²`; its derivative with respect to `b` at the selected
pitchfork voltage is `4√15`. Thus varying `b` changes the quadratic coefficient to first order.

Sources: Franci, Drion and Sepulchre, §3, Eqs. (7)–(8b), https://doi.org/10.1137/120875016.
The parameter derivative is derived from the exact activation in Eq. (2). -/
theorem unfolding_directions :
    (∀ b i, reduced b 0 i 0 = i) ∧
    (∀ b, iteratedDeriv 2 (reduced b 0 0) 0 = 2 - 2 * deriv activation (-1 - b) ^ 2) ∧
    HasDerivAt (fun b => iteratedDeriv 2 (reduced b 0 0) 0) (4 * Real.sqrt 15) criticalVoltage := by
  have hQ (b : ℝ) : iteratedDeriv 2 (reduced b 0 0) 0 = 2 - 2 * deriv activation (-1 - b) ^ 2 := by
    have h := (SquaredOffset.derivatives_at_zero (f := fun x : ℝ => x ^ 2 - x ^ 3 / 3)
      (by fun_prop) (analyticAt_increment b 0).contDiffAt (by simp [increment])).2.1
    rw [show reduced b 0 0 = (fun x => x ^ 2 - x ^ 3 / 3 - (increment b x + 0) ^ 2) from
      funext fun _ => add_zero _, h, fast_jet, (inc_hasDerivAt b 0).deriv]
    norm_num [Nat.factorial]
  refine ⟨fun b i => by simp [reduced, increment], hQ, ?_⟩
  simp_rw [hQ]
  have h := critical_slope_derivative.comp criticalVoltage ((hasDerivAt_id _).const_sub (-1))
  exact (((h.pow 2).const_mul 2).const_sub 2).congr_deriv (by
    simp [Function.comp_def, slope_one]; ring)

open Set Filter Topology in
/-- At critical half-activation voltage and current `2/3`, fix any nonzero rate `ε`.
There is `0<r<3` such that for every sufficiently small signed offset `d`, there are exactly
three distinct equilibrium voltages `V=x-1` with `-r<x<r` if `d<0`, and exactly one if
`d≥0`. Recovery is uniquely determined by each voltage. The physical recovery offset is
`d-N(-1-b)` with `b` the critical half-activation voltage.

Sources: Franci, Drion and Sepulchre, §3, Fig. 6B, https://doi.org/10.1137/120875016.
The count is derived here from the exact crossing and tangent branches. -/
theorem local_equilibrium_count (ε : ℝ) (hε : ε ≠ 0) :
    let b := criticalVoltage
    ∃ r ∈ Ioo (0 : ℝ) 3, ∀ᶠ d in 𝓝 (0 : ℝ),
      {x ∈ Ioo (-r) r | ∃ n, field b (d - activation (-1 - b)) (2 / 3) ε (x - 1) n = 0}.ncard =
        if d < 0 then 3 else 1 := by
  let S := fun x : ℝ => Real.sqrt (1 - x / 3)
  let A := fun x : ℝ => x * S x
  let g := increment criticalVoltage
  let p := A - g
  let q := -A - g
  have hS : ContDiffAt ℝ 2 S 0 := by dsimp [S]; fun_prop (disch := norm_num)
  have hA : ContDiffAt ℝ 2 A 0 := contDiffAt_id.mul hS
  have hg : ContDiffAt ℝ 2 g 0 := (analyticAt_increment criticalVoltage 0).contDiffAt
  have hS' : HasDerivAt S (-(1 / 6)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).div_const 3).const_sub 1).sqrt (by norm_num)
    exact h.congr_deriv (by norm_num)
  have hA' : deriv A 0 = 1 := ((hasDerivAt_id (0 : ℝ)).mul hS').deriv.trans (by norm_num [S])
  have hA'' : iteratedDeriv 2 A 0 = -(1 / 3) := by
    change iteratedDeriv 2 (fun x : ℝ => id x * S x) 0 = _
    rw [iteratedDeriv_fun_mul contDiffAt_id hS]
    norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_id, hS'.deriv]
  have hg' : deriv g 0 = 1 := by simpa [g, slope_one] using (inc_hasDerivAt criticalVoltage 0).deriv
  have ha := hA.differentiableAt (by norm_num)
  have hd := hg.differentiableAt (by norm_num)
  have hp' : deriv p 0 = 0 := by rw [deriv_sub ha hd, hA', hg']; norm_num
  have hq' : deriv q 0 < 0 := by
    rw [deriv_sub ha.neg hd, ha.hasDerivAt.neg.deriv, hA', hg']
    norm_num
  have hp'' : deriv (deriv p) 0 < 0 := by
    have h : iteratedDeriv 2 p 0 < 0 := by
      rw [iteratedDeriv_sub hA hg, hA'', inc_second]
      linarith [Real.sqrt_nonneg 15]
    rwa [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
  obtain ⟨r, hr, h⟩ := Real.local_fiber_count_of_fold_crossing (s := 3) (by norm_num)
    (hp := hA.sub hg) (hq := (hA.neg.sub hg).of_le (by norm_num))
    (show p 0 = 0 by simp [p, A, g, increment]) (show q 0 = 0 by simp [q, A, g, increment])
    hp' hp'' hq'
  refine ⟨r, hr, h.mono fun d he => ?_⟩
  convert he using 2
  ext x
  simp only [mem_ofPred_eq]
  by_cases hx : x ∈ Ioo (-r) r
  · simp only [hx, true_and]
    have hE (n : ℝ) := equilibrium_iff criticalVoltage d 0 ε x n hε
    simp only [zero_add] at hE
    have hV := reduced_zero_iff_branches criticalVoltage d x (hx.2.trans hr.2).le
    constructor
    · rintro ⟨n, hn⟩
      exact (hV.mp ((hE n).mp hn).2).elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
    · intro e
      exact ⟨_, (hE _).mpr ⟨rfl, hV.mpr (e.elim (fun t => Or.inl t.symm)
        (fun t => Or.inr t.symm))⟩⟩
  · simp [hx]

/-- For real slope `k`, shift `d` and excess current `i`, put `a=1-k²`. In the polynomial
`v²-v³/3-(k v+d)²+i` on the tangent line `u=0`, the translations `v=z+a`, `d=l-k a` give
`-z³/3-l²+α+βz+γzl`, with `α=i+2a³/3+k²a²`, `β=a²+2k²a` and `γ=-2k`.
This is an identity of polynomials, not a replacement of the nonlinear recovery nullcline.

Sources: Derived from Franci, Drion and Sepulchre, §3, Eq. (7),
https://doi.org/10.1137/120875016. Compare their winged-cusp unfolding in *Modeling the
modulation of neuronal bursting*, §2, Eqs. (4)–(5), https://arxiv.org/abs/1305.7364. -/
theorem tangent_polynomial_translation (k i z l : ℝ) :
    let a := 1 - k ^ 2
    (z + a) ^ 2 - (z + a) ^ 3 / 3 - (k * (z + a) + (l - k * a)) ^ 2 + i =
      -(z ^ 3) / 3 - l ^ 2 + (i + 2 * a ^ 3 / 3 + k ^ 2 * a ^ 2) +
        (a ^ 2 + 2 * k ^ 2 * a) * z - 2 * k * z * l := by
  dsimp only
  ring

end MirroredFitzHughNagumo
