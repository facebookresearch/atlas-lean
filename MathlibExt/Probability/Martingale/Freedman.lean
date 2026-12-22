/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import MathlibExt.Probability.DoobLpInequality
public import MathlibExt.Probability.Statistics.Sequential.Ville
public import MathlibExt.Probability.AzumaInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Freedman's inequality with a predictable variance budget

A positive excursion and a small bracket must occur at the **same** time. The Bennett
test process pays for conditional squared increments, not for a deterministic sum of
squared ranges or the realized sum of squares. Only an upper increment bound is needed.
For a martingale these conditional second moments are conditional variances; the extension
to supermartingales uses second moments without subtracting the conditional drift.

Reference: J. A. Tropp, *Freedman’s inequality for matrix martingales*, arXiv:1101.3039v1,
Theorem 1.1 and §3.1 (2011); D. A. Freedman, *On tail probabilities for martingales*,
Ann. Probab. 3 (1975), 100–118, Theorem 1.6.
-/

noncomputable section

namespace MeasureTheory.Freedman

open Real Filter Finset
open scoped ProbabilityTheory ENNReal

private def remFactor (u : ℝ) := ∫ t in (0 : ℝ)..1, (1 - t) * exp (t * u)
private lemma rem_eq (u : ℝ) : u ^ 2 * remFactor u = exp u - 1 - u := by
  let F (t : ℝ) := (1 + (1 - t) * u) * exp (t * u)
  have der (t : ℝ) : HasDerivAt F (u ^ 2 * ((1 - t) * exp (t * u))) t := by
    unfold F
    convert (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const u).const_add 1).mul
      (((hasDerivAt_id t).mul_const u).exp)) using 1
    all_goals try funext z
    all_goals simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    ring_nf
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ der t)
    (a := (0 : ℝ)) (b := (1 : ℝ))
    ((by fun_prop : Continuous (fun t : ℝ ↦ u ^ 2 * ((1 - t) * exp (t * u)))).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul] at eq; change u ^ 2 * remFactor u = _ at eq
  simpa [F, sub_sub] using eq
private lemma rem_mono : Monotone remFactor := by
  intro x y h; apply intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous (fun t : ℝ ↦ (1 - t) * exp (t * x))).intervalIntegrable ..)
    ((by fun_prop : Continuous (fun t : ℝ ↦ (1 - t) * exp (t * y))).intervalIntegrable ..)
  intro t ht
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.1))
    (sub_nonneg.mpr ht.2)

/-- **One-sided Bennett coefficient.** For an upper jump bound $b>0$ and tilt $t\ge0$,
$g_b(t)=(e^{tb}-1-tb)/b^2$ is the coefficient multiplying conditional second moments.

Source: J. A. Tropp, *Freedman's inequality for matrix martingales*,
[arXiv:1101.3039v1, Lemma 3.2, p. 7](https://arxiv.org/pdf/1101.3039v1#page=7), scalar rescaling. -/
@[expose] public def coefficient (b t : ℝ) : ℝ := (exp (t * b) - 1 - t * b) / b ^ 2

private lemma coeff_nn (b t : ℝ) : 0 ≤ coefficient b t := by
  apply div_nonneg _ (sq_nonneg _); linarith [add_one_le_exp (t * b)]

/-- **Exponential majorant for an upward-bounded jump.** For $x\le b$, $b>0$ and $t\ge0$,
$e^{tx}\le1+tx+g_b(t)x^2$. The lower tail of $x$ is unrestricted, and equality holds at
the upper endpoint by substitution.

Source: scalar majorization behind Tropp,
[Lemma 3.2, p. 7](https://arxiv.org/pdf/1101.3039v1#page=7); proved here by integrating
the exponential remainder. -/
public theorem exp_jump_le {b t x : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hx : x ≤ b) :
    exp (t * x) ≤ 1 + t * x + coefficient b t * x ^ 2 := by
  have c : coefficient b t = t ^ 2 * remFactor (t * b) := by
    unfold coefficient; rw [div_eq_iff (pow_ne_zero _ hb.ne'), ← rem_eq]; ring
  rw [c]
  have bound := mul_le_mul_of_nonneg_left (rem_mono (mul_le_mul_of_nonneg_left hx ht))
    (sq_nonneg (t * x))
  linarith only [show exp (t * x) - 1 - t * x ≤ t ^ 2 * remFactor (t * b) * x ^ 2 by calc
    _ = (t * x) ^ 2 * remFactor (t * x) := (rem_eq _).symm
    _ ≤ _ := bound.trans_eq (by ring)]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}

/-- **Conditional one-sided Bennett bound.** Suppose $b>0$, $D\le b$ almost surely, and $D$ has
finite second moment and nonpositive conditional mean. For every $t\ge0$, the conditional mean of
$e^{tD}$ is at most $1+g_b(t)\,\mathbb E[D^2\mid\mathcal F]$. No lower bound on $D$ is used.

Source: scalar conditional form of Tropp,
[§3.1, Lemma 3.2, p. 7](https://arxiv.org/pdf/1101.3039v1#page=7); the linear right side
and extension to nonpositive conditional means are proved here. -/
public theorem condExp_exp_jump {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {D : Ω → ℝ}
    (hD : MemLp D 2 μ) (drift : μ[D | m] ≤ᵐ[μ] 0) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (cap : ∀ᵐ w ∂μ, D w ≤ b) :
    μ[(fun w ↦ exp (t * D w)) | m] ≤ᵐ[μ]
      fun w ↦ 1 + coefficient b t * (μ[(fun z ↦ D z ^ 2) | m]) w := by
  let c := coefficient b t
  have di := hD.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have ei : Integrable (fun w ↦ exp (t * D w)) μ := by
    apply Integrable.of_bound (continuous_exp.comp_aestronglyMeasurable (di.1.const_mul t))
      (exp (t * b))
    filter_upwards [cap] with w hw; rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw ht)
  let Q : Ω → ℝ := fun w ↦ D w ^ 2
  have qi : Integrable Q μ := hD.integrable_sq
  have i₁ : Integrable ((fun _ : Ω ↦ (1 : ℝ)) + t • D) μ := (integrable_const _).add (di.smul _)
  have mono := condExp_mono ei (i₁.add (qi.smul c))
    (cap.mono (fun w hw ↦ exp_jump_le hb ht hw)) (m := m)
  filter_upwards [mono, condExp_add i₁ (qi.smul c) m,
    condExp_add (integrable_const (1 : ℝ)) (di.smul t) m,
    condExp_smul t D m, condExp_smul c Q m, drift] with w hw a a' b' c' hd
  rw [a, Pi.add_apply, a', Pi.add_apply, condExp_const hm, b', c',
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hw
  apply hw.trans
  change 1 + t * (μ[D | m]) w + c * (μ[Q | m]) w ≤ 1 + c * (μ[Q | m]) w
  linarith [mul_nonpos_of_nonneg_of_nonpos ht hd]

/-- **Exponential process compensated by the predictable bracket.** At time $n$ the value
is $\exp(t(M_n-M_0)-g_b(t)V_n)$, where $V_n$ is the sum of the conditional squared jumps.
It starts at one even when $M_0$ is random.

Source: scalar version of Tropp, [§2.2, (2.2), pp. 4–5](https://arxiv.org/pdf/1101.3039v1#page=4),
with the coefficient of §3.1. -/
@[expose] public def testProcess (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (b t : ℝ) (n : ℕ) (w : Ω) : ℝ :=
  exp (t * (M n w - M 0 w) - coefficient b t * predictableQuadraticVariation μ ℱ M n w)

variable (hM : Supermartingale M ℱ μ) (h₂ : ∀ n, MemLp (M (n + 1) - M n) 2 μ)
  {b : ℝ} (hb : 0 < b) (cap : ∀ n, ∀ᵐ w ∂μ, M (n + 1) w - M n w ≤ b)

include hM h₂ hb cap in
/-- **Freedman's test supermartingale.** For a real supermartingale on a probability space,
assume each jump has finite second moment and is bounded above almost surely by $b>0$.
Then at every nonnegative tilt the compensated exponential process is a nonnegative
supermartingale starting at one. Neither the jumps nor the starting value need a
deterministic lower bound.

Source: scalar version of Tropp, [Lemma 2.1, pp. 4–5](https://arxiv.org/pdf/1101.3039v1#page=4)
and Lemma 3.2, p. 7. The nonpositive-drift version is derived here. -/
public theorem test_supermartingale {t : ℝ} (ht : 0 ≤ t) :
    Supermartingale (testProcess μ ℱ M b t) ℱ μ ∧ 0 ≤ testProcess μ ℱ M b t ∧
      testProcess μ ℱ M b t 0 = fun _ ↦ 1 := by
  let D n := M (n + 1) - M n
  let Q n := μ[(fun w ↦ D n w ^ 2) | ℱ n]
  let V := predictableQuadraticVariation μ ℱ M
  let c := coefficient b t
  let Z := testProcess μ ℱ M b t
  have nn := coeff_nn b t
  have qnn (n) : 0 ≤ᵐ[μ] Q n := condExp_nonneg (ae_of_all _ fun w ↦ sq_nonneg (D n w))
  have vs (n) : V (n + 1) = V n + Q n := by
    funext w; simp [V, Q, D, predictableQuadraticVariation, Pi.sub_apply, sum_range_succ]
  have vm (n) : StronglyMeasurable[ℱ n] (V n) := by
    apply Finset.stronglyMeasurable_fun_sum; intro i hi
    exact stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_of_lt (mem_range.mp hi)))
  have za : StronglyAdapted ℱ Z := fun n ↦ continuous_exp.comp_stronglyMeasurable
    ((((hM.stronglyMeasurable n).sub
      ((hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le _)))).const_mul t).sub
      ((vm n).const_mul c))
  have z0 : Z 0 = fun _ ↦ 1 := by funext w; simp [Z, testProcess, predictableQuadraticVariation]
  let F n : Ω → ℝ := fun w ↦ exp (t * D n w)
  let K n : Ω → ℝ := fun w ↦ exp (-c * Q n w)
  have split (n) : Z (n + 1) = Z n * K n * F n := by
    funext w
    change exp (t * (M (n + 1) w - M 0 w) - c * V (n + 1) w) =
      exp (t * (M n w - M 0 w) - c * V n w) * exp (-c * Q n w) *
        exp (t * (M (n + 1) w - M n w))
    rw [vs, Pi.add_apply, ← exp_add, ← exp_add]; congr 1; ring
  have km (n) : StronglyMeasurable[ℱ n] (K n) :=
    continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_condExp.const_mul (-c))
  have kb (n) : ∀ᵐ w ∂μ, ‖K n w‖ ≤ 1 := by
    filter_upwards [qnn n] with w h; rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nn) h)
  have fm (n) : AEStronglyMeasurable (F n) μ :=
    continuous_exp.comp_aestronglyMeasurable ((h₂ n).aestronglyMeasurable.const_mul t)
  have fb (n) : ∀ᵐ w ∂μ, ‖F n w‖ ≤ exp (t * b) := by
    filter_upwards [cap n] with w h; rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)
  have fi (n) : Integrable (F n) μ := Integrable.of_bound (fm n) _ (fb n)
  have zi (n) : Integrable (Z n) μ := by
    induction n with
    | zero => rw [z0]; exact integrable_const _
    | succ n ih =>
      rw [split]
      exact (ih.mul_bdd ((km n).mono (ℱ.le n)).aestronglyMeasurable (kb n)).mul_bdd (fm n) (fb n)
  refine ⟨supermartingale_nat za zi (fun n ↦ ?_), fun _ _ ↦ (exp_pos _).le, z0⟩
  have drift : μ[D n | ℱ n] ≤ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (hM.integrable (n + 1)) (hM.integrable n) (ℱ n),
      hM.condExp_ae_le n.le_succ] with w h₁ h₀
    rw [condExp_of_stronglyMeasurable (ℱ.le n) (hM.stronglyMeasurable n) (hM.integrable n)] at h₁
    change (μ[M (n + 1) - M n | ℱ n]) w ≤ 0; rw [h₁, Pi.sub_apply]; exact sub_nonpos.mpr h₀
  have cond := condExp_exp_jump (ℱ.le n) (h₂ n) drift hb ht (cap n)
  have pull := condExp_mul_of_stronglyMeasurable_left ((za n).mul (km n))
    ((split n) ▸ zi (n + 1)) (fi n)
  change μ[Z (n + 1) | ℱ n] ≤ᵐ[μ] Z n
  rw [split]; filter_upwards [cond, pull] with w h hw
  rw [hw, Pi.mul_apply, Pi.mul_apply]
  calc
    _ ≤ Z n w * K n w * (1 + c * Q n w) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (exp_pos _).le (exp_pos _).le)
    _ ≤ Z n w * K n w * exp (c * Q n w) :=
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (c * Q n w)])
        (mul_nonneg (exp_pos _).le (exp_pos _).le)
    _ = _ := by
      rw [mul_assoc]; change Z n w * (exp (-c * Q n w) * exp (c * Q n w)) = _
      rw [← exp_add]; simp

/-- **Crossing before the variance budget is exceeded.** At some discrete time the
increase over the starting value reaches $x$ and the predictable quadratic variation
at that very time is at most $v$. Time zero is included.

Source: D. A. Freedman, *On tail probabilities for martingales*, Ann. Probab. 3 (1975),
100–118, Theorem 1.6; J. A. Tropp, [Theorem 1.1, p. 2](https://arxiv.org/pdf/1101.3039v1#page=2). -/
@[expose] public def crossing (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (x v : ℝ) : Set Ω :=
  {w | ∃ n, x ≤ M n w - M 0 w ∧ predictableQuadraticVariation μ ℱ M n w ≤ v}

include hM h₂ hb cap in
/-- **Crossing estimate at a fixed exponential tilt.** For a real supermartingale with
square-integrable jumps bounded above by $b>0$, the probability of reaching gain $x$ at a
time with accumulated conditional second moments at most $v$ is at most $\exp(-tx+g_b(t)v)$
for every $t\ge0$.

Source: scalar specialization of Tropp,
[Theorem 2.3, pp. 5–6](https://arxiv.org/pdf/1101.3039v1#page=5),
using Ville's inequality for the exponential test. -/
public theorem crossing_tilt (x v : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (crossing μ ℱ M x v) ≤ exp (-t * x + coefficient b t * v) := by
  let a := exp (t * x - coefficient b t * v)
  have ⟨sup, nn, z⟩ := test_supermartingale hM h₂ hb cap ht
  have sub : crossing μ ℱ M x v ⊆ {w | ∃ n, a ≤ testProcess μ ℱ M b t n w} := by
    rintro w ⟨n, hn, hv⟩; refine ⟨n, exp_le_exp.mpr ?_⟩
    exact sub_le_sub (mul_le_mul_of_nonneg_left hn ht)
      (mul_le_mul_of_nonneg_left hv (coeff_nn b t))
  have V := sup.ville_maximal_ineq nn (a := a) (exp_pos _)
  rw [z, integral_const] at V; simp only [probReal_univ, one_smul] at V
  have H := (mul_le_mul_of_nonneg_left (measureReal_mono sub (measure_ne_top _ _))
    (exp_pos _).le).trans V
  apply (le_div_iff₀ (exp_pos (t * x - coefficient b t * v))).mpr
    (by simpa [a, mul_comm] using H) |>.trans_eq
  rw [one_div, ← exp_neg]; congr 1; ring

open InformationTheory

/-- **Optimal exponential tilt.** For $b>0$, $x\ge0$ and $v>0$, the nonnegative tilt
$t_*=\log(1+bx/v)/b$ minimizes $-tx+vg_b(t)$ over all real $t$. The minimum is
$-(v/b^2)h(bx/v)$, where $h(u)=(1+u)\log(1+u)-u$.

Source: Tropp, [proof of Theorem 3.1, p. 7](https://arxiv.org/pdf/1101.3039v1#page=7),
scalar rescaling; the minimum is witnessed explicitly. -/
public theorem optimal_tilt {b x v : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hv : 0 < v) :
    let t₀ := log (1 + b * x / v) / b
    0 ≤ t₀ ∧ -t₀ * x + coefficient b t₀ * v = -(v / b ^ 2) * klFun (1 + b * x / v) ∧
      ∀ t : ℝ, -t₀ * x + coefficient b t₀ * v ≤ -t * x + coefficient b t * v := by
  intro t₀
  have up : 0 < 1 + b * x / v := by positivity
  have et : exp (t₀ * b) = 1 + b * x / v := by dsimp [t₀]; rw [div_mul_cancel₀ _ hb.ne', exp_log up]
  refine ⟨div_nonneg (log_nonneg (by linarith [div_nonneg (mul_nonneg hb.le hx) hv.le])) hb.le, ?_,
    fun t ↦ ?_⟩
  · unfold coefficient; rw [et, klFun_apply]; dsimp [t₀]; field_simp; ring
  · have aff := mul_le_mul_of_nonneg_right (add_one_le_exp ((t - t₀) * b)) (exp_pos (t₀ * b)).le
    rw [← exp_add, show (t - t₀) * b + t₀ * b = t * b by ring, et] at aff
    unfold coefficient; rw [et]; field_simp [hb.ne', hv.ne'] at aff ⊢; nlinarith only [aff]

private lemma positive_primitive (F G : ℝ → ℝ) (zero : 0 ≤ F 0)
    (der : ∀ x, 0 ≤ x → HasDerivAt F (G x) x) (nn : ∀ x, 0 ≤ x → 0 ≤ G x)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ F u := by
  have mono : MonotoneOn F (Set.Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x hx ↦ (der x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (der x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ nn x (interior_subset hx))
  exact zero.trans (mono (Set.mem_Ici.mpr le_rfl) hu hu)

/-- **Bernstein lower bound for the Bennett rate.** On $u\ge0$ one has
$h(u)\ge u^2/[2(1+u/3)]$, where $h(u)=(1+u)\log(1+u)-u$. This is the step that gives
Freedman's factor $1/3$ in the denominator.

Source: Tropp, [proof of Theorem 1.2, p. 7](https://arxiv.org/pdf/1101.3039v1#page=7). -/
public theorem bernstein_le_klFun {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ klFun (1 + u) := by
  let F (x : ℝ) := (6 + 2 * x) * klFun (1 + x) - 3 * x ^ 2
  let G (x : ℝ) := 2 * klFun (1 + x) + (6 + 2 * x) * log (1 + x) - 6 * x
  have derK (x : ℝ) (hx : 0 ≤ x) : HasDerivAt (fun z ↦ klFun (1 + z)) (log (1 + x)) x := by
    simpa [Function.comp_def] using (hasDerivAt_klFun (x := 1 + x) (by positivity)).comp x
      ((hasDerivAt_id x).const_add 1)
  have derF (x : ℝ) (hx : 0 ≤ x) : HasDerivAt F (G x) x := by
    unfold F G
    convert! ((((hasDerivAt_id x).const_mul 2).const_add 6).mul (derK x hx)).sub
      (((hasDerivAt_id x).pow 2).const_mul 3) using 1
    simp only [id_eq]; ring
  let H (x : ℝ) := 4 * log (1 + x) + (6 + 2 * x) / (1 + x) - 6
  have derG (x : ℝ) (hx : 0 ≤ x) : HasDerivAt G (H x) x := by
    have dl := ((hasDerivAt_id x).const_add 1).log (show 1 + x ≠ 0 by positivity)
    unfold H G
    convert! (((derK x hx).const_mul 2).add
      ((((hasDerivAt_id x).const_mul 2).const_add 6).mul dl)).sub
      ((hasDerivAt_id x).const_mul 6) using 1
    simp only [id_eq]; ring
  have Hpos (x : ℝ) (hx : 0 ≤ x) : 0 ≤ H x := by
    have q := one_sub_inv_le_log_of_pos (show 0 < 1 + x by positivity)
    dsimp [H]; field_simp at q ⊢; linarith
  have gpos := fun (x : ℝ) (hx : 0 ≤ x) ↦
    positive_primitive G H (by norm_num [G, klFun_one]) derG Hpos hx
  have nn := positive_primitive F G (by simp [F, klFun_one]) derF gpos hu
  dsimp [F] at nn; apply (div_le_iff₀ (by positivity)).mpr; linarith

include hM h₂ hb cap in
/-- **Time-uniform Bennett inequality for predictable variation.** For a real
supermartingale with square-integrable jumps bounded above by $b>0$, the probability
that its gain reaches $x\ge0$ at some time with bracket at most $v>0$ is at most
$\exp[-(v/b^2)h(bx/v)]$. The starting value need not vanish.

Source: Tropp, [Theorem 3.1, pp. 6–7](https://arxiv.org/pdf/1101.3039v1#page=6), in dimension one;
the nonpositive-drift extension and centering at the initial value are derived here. -/
public theorem crossing_bennett {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    μ.real (crossing μ ℱ M x v) ≤ exp (-(v / b ^ 2) * klFun (1 + b * x / v)) := by
  have opt := optimal_tilt hb hx hv
  exact (crossing_tilt hM h₂ hb cap x v opt.1).trans_eq (congrArg exp opt.2.1)

include hM h₂ hb cap in
/-- **Freedman's martingale inequality.** A real martingale, or more generally a
supermartingale, with square-integrable jumps bounded above by $b>0$ satisfies
$\Pr(\exists n:M_n-M_0\ge x,\ V_n\le v)\le\exp[-x^2/(2(v+bx/3))]$ for $x\ge0$ and
$v>0$, with $V$ the sum of conditional second moments of the jumps. For a martingale these are
conditional variances. No lower jump bound is imposed.

Source: D. A. Freedman, *On tail probabilities for martingales*, Ann. Probab. 3 (1975),
100–118, Theorem 1.6; Tropp, [Theorem 1.1, p. 2](https://arxiv.org/pdf/1101.3039v1#page=2),
for martingales started at zero. The supermartingale extension is proved here. -/
public theorem crossing_freedman {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    μ.real (crossing μ ℱ M x v) ≤ exp (-x ^ 2 / (2 * (v + b * x / 3))) := by
  apply (crossing_bennett hM h₂ hb cap hx hv).trans; apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonpos_left (bernstein_le_klFun (u := b * x / v) (by positivity))
    (neg_nonpos.mpr (div_nonneg hv.le (sq_nonneg b)))
  refine h.trans_eq ?_; field_simp

include hM h₂ hb cap in
/-- **Zero variance budget.** For a real supermartingale with square-integrable jumps
bounded above by $b>0$, the probability of reaching gain $x>0$ with accumulated
conditional second moments at most zero is zero.

Source: derived here by sending the tilt to infinity in the scalar bound of Tropp,
[Theorem 2.3, pp. 5–6](https://arxiv.org/pdf/1101.3039v1#page=5). -/
public theorem crossing_zero {x : ℝ} (hx : 0 < x) : μ.real (crossing μ ℱ M x 0) = 0 := by
  have lim := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hx)
  apply le_antisymm _ measureReal_nonneg; apply ge_of_tendsto' lim; intro n
  simpa [Function.comp_def, neg_mul] using
    crossing_tilt hM h₂ hb cap x 0 (Nat.cast_nonneg (α := ℝ) n)

/-- **Finite-horizon Bennett bound for a supermartingale.** Assume the process is a
supermartingale throughout. Only the jumps from $k$ to $k+1$ with $k<N$ need be
square-integrable and bounded above by $b>0$. For $x\ge0$ and $v>0$, the probability of a
gain of at least $x$ by time $N$ while the bracket at that time is at most $v$ is bounded by
$\exp[-(v/b^2)h(bx/v)]$, where $h(u)=(1+u)\log(1+u)-u$.

Source: bounded-horizon consequence of Tropp,
[Theorem 3.1, pp. 6–7](https://arxiv.org/pdf/1101.3039v1#page=6); obtained here by
freezing the process after $N$. -/
public theorem crossing_bennett_to (hM : Supermartingale M ℱ μ) (N : ℕ) {b x v : ℝ}
    (hb : 0 < b) (hx : 0 ≤ x) (hv : 0 < v) (h₂ : ∀ k < N, MemLp (M (k + 1) - M k) 2 μ)
    (hc : ∀ k < N, ∀ᵐ w ∂μ, M (k + 1) w - M k w ≤ b) :
    μ.real {w | ∃ k ≤ N, x ≤ M k w - M 0 w ∧ predictableQuadraticVariation μ ℱ M k w ≤ v} ≤
      exp (-(v / b ^ 2) * klFun (1 + b * x / v)) := by
  let Y k := M (min k N)
  have ya : StronglyAdapted ℱ Y := fun k ↦ (hM.stronglyMeasurable _).mono (ℱ.mono (min_le_left k N))
  have ys : Supermartingale Y ℱ μ := by
    apply supermartingale_nat ya (fun _ ↦ hM.integrable _) (fun k ↦ ?_)
    by_cases h : k < N
    · simpa only [Y, min_eq_left (by omega : k + 1 ≤ N), min_eq_left h.le]
      using hM.condExp_ae_le k.le_succ
    · have eq : Y (k + 1) = Y k := by
        simp only [Y, min_eq_right (by omega : N ≤ k + 1), min_eq_right (by omega : N ≤ k)]
      rw [eq, condExp_of_stronglyMeasurable (ℱ.le _) (ya k) (hM.integrable _)]
  have yd k : Y (k + 1) - Y k = if k < N then M (k + 1) - M k else 0 := by
    by_cases h : k < N
    · simp [Y, h, min_eq_left h.le]
    · simp [Y, h, min_eq_right (by omega : N ≤ k + 1), min_eq_right (by omega : N ≤ k)]
  have y₂ k : MemLp (Y (k + 1) - Y k) 2 μ := by
    rw [yd]; split_ifs with h; exacts [h₂ k h, MemLp.zero]
  have yc k : ∀ᵐ w ∂μ, Y (k + 1) w - Y k w ≤ b := by
    change ∀ᵐ w ∂μ, (Y (k + 1) - Y k) w ≤ b
    rw [yd]; split_ifs with h; exacts [hc k h, ae_of_all μ (fun _ ↦ hb.le)]
  apply le_trans _ (crossing_bennett ys y₂ hb yc hx hv)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w ⟨k, hk, gain, budget⟩; refine ⟨k, by simpa [Y, min_eq_left hk] using gain, ?_⟩
  suffices eq : predictableQuadraticVariation μ ℱ Y k w = predictableQuadraticVariation μ ℱ M k w
    by rwa [eq]
  unfold predictableQuadraticVariation; apply sum_congr rfl; intro i hi; have lt := mem_range.mp hi
  simp only [Y, min_eq_left (by omega : i + 1 ≤ N), min_eq_left (by omega : i ≤ N)]

/-- **Terminal tail using both range and variance information.** For a martingale at a
fixed horizon, take the better of Azuma's deterministic range estimate and the Bennett
estimate at variance budget $v$ plus the probability of overrunning that budget. The
one-sided jump cap $b$ can be smaller than the absolute bounds $c_i$, and no future
jump needs either numerical bound.

Source: combination proved here of the bounded-differences estimate of Azuma (1967)
and the scalar case of Tropp, [Theorem 3.1, pp. 6–7](https://arxiv.org/pdf/1101.3039v1#page=6). -/
public theorem terminal_azuma_bennett (hM : Martingale M ℱ μ) (N : ℕ) (c : ℕ → ℝ) {b x v : ℝ}
    (hb : 0 < b) (hx : 0 < x) (hv : 0 < v) (hc : ∀ k < N, ∀ᵐ w ∂μ, M (k + 1) w - M k w ≤ b)
    (ha : ∀ i ∈ Icc 1 N, ∀ᵐ w ∂μ, |M i w - M (i - 1) w| ≤ c i) :
    μ.real {w | x ≤ M N w - M 0 w} ≤ min (exp (-x ^ 2 / (2*∑ i ∈ Icc 1 N, c i ^ 2)))
      (exp (-(v / b ^ 2) * klFun (1 + b * x / v)) +
        μ.real {w | v < predictableQuadraticVariation μ ℱ M N w}) := by
  apply le_min
  · have H := (hM.hasSubgaussianMGF_sub_of_abs_sub_le ha).measure_ge_le hx.le
    simpa using H
  · have q k (hk : k < N) : MemLp (M (k + 1) - M k) 2 μ := by
      apply MemLp.of_bound (((hM.integrable (k + 1)).sub (hM.integrable k)).1) (c (k + 1))
      simpa only [Nat.add_sub_cancel, Pi.sub_apply, Real.norm_eq_abs] using
        ha (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have bd := crossing_bennett_to hM.supermartingale N hb hx.le hv q hc
    refine (measureReal_mono
      (s₂ := {w | ∃ k ≤ N, x ≤ M k w - M 0 w ∧
        predictableQuadraticVariation μ ℱ M k w ≤ v} ∪
        {w | v < predictableQuadraticVariation μ ℱ M N w}) ?_ (measure_ne_top _ _)).trans
      ((measureReal_union_le ..).trans (add_le_add bd le_rfl))
    intro w hw; rcases le_or_gt (predictableQuadraticVariation μ ℱ M N w) v with h|h
    · exact Or.inl ⟨N, le_rfl, hw, h⟩
    · exact Or.inr h

end MeasureTheory.Freedman
