/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Growth with copying from leaders

Eeckhout and Jovanovic study a growth model in which a firm's productivity depends on the
knowledge of the firms ahead of it, which it can partly copy. In a steady state every firm's
capital grows by the same factor `x`, the elasticity of access to knowledge is a constant `ε`, and
the distribution of relative sizes `z = k/K` has density `h(z) = ε z^(-1-ε/β) / (β α(z))` on its
support `[z_m, 1]`, where `β` is the strength of the spillover and `α` the copying weight.

## Main definitions

* `Model`: the adjustment cost `C`, the depreciation rate `δ`, the discount factor `ρ`, the
  utility curvature `γ`, the spillover strength `β` and the copying weight `α`.
* `Model.growthFunction`: the steady-state growth function.
* `Model.IsEquilibrium`: a steady-state equilibrium `(x, z_m, ε, h)`.
* `IsPercentile`: a `p`-th percentile of the equilibrium distribution.

## Main results

* `Model.strictMonoOn_growthFunction`: for `γ ≥ 1`, `Ψ` is strictly increasing.
* `Model.IsEquilibrium.percentile_strictMono`: the percentiles depend on `ε` and `β` through
  `ε/β` only, rise with it, fall with `β` and rise with `ε`.
* `tendsto_percentile_zero`: as `β → 0`, the lower end `z_m` of the support tends to `1`.

## Implementation notes

The definitions state the model's parameters, `Ψ`, the conditions that a steady-state equilibrium
puts on its scalars and its density, and percentiles. The source's dynamic model is not stated:
the production function `y = A_t(k) k`, the firm's value `v_t`, the elasticity of access
`ε_t(k)`, the consumer's preferences, the access function `A_t(k)` built from the supremum `K_t`
of capital and the density `h_t` of `k/K_t` across firms, and the growth of every firm's capital
by the factor `x`. These need a population of firms, with capital paths, that the source leaves
implicit. The results use only `Ψ` and the equilibrium density, so they hold for every tuple that
meets the stated conditions.

The helper `tailIntegral` is the source's `Φ(a, z) = a ∫_z^1 s^(-1-a)/α(s) ds` of (22), and
`percentile α a p` is the solution `z ∈ (0, 1]` of `Φ(a, z) = 1 - p`: by
`Model.IsEquilibrium.percentile_strictMono`, the `p`-th percentile of every equilibrium with
`ε/β = a`.

## References

* J. Eeckhout and B. Jovanovic, *Knowledge spillovers and inequality*, American Economic Review
  92(5) (2002), 1290–1307, the typeset journal article (the version read): Sections I–IV.A
  (pp. 1292–1296) and the Appendix (p. 1306).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Domains.Economics.KnowledgeSpillovers

noncomputable section

/-- **Growth model with copying from leaders.** The growth model with copying from leaders has an
adjustment cost function $C$, differentiable on $(0, \infty)$ with $C' > 0$ and $C'' > 0$ there
and $C(1 - \delta) = 0$ for a depreciation rate $\delta \in (0, 1)$, a discount factor
$\rho \in (0, 1)$, a utility curvature $\gamma > 0$, a spillover strength $\beta > 0$ and a
copying weight $\alpha \colon (0, 1] \to (0, \infty)$, continuous and bounded.

Source's version: the source assumes $\alpha \ge 0$ and states $\rho < 1$ for the discount factor
of the consumer's utility $\sum_t \rho^t c_t^{1 - \gamma}/(1 - \gamma)$; here $\alpha$ is
positive, continuous and bounded on $(0, 1]$, and $\rho > 0$.

Source: J. Eeckhout and B. Jovanovic, "Knowledge spillovers and inequality", American Economic
Review 92(5) (2002), 1290–1307 (the version read: the typeset journal article): Section I, the
adjustment costs and the consumer's problem (pp. 1292–1293), and Section II, (11) (p. 1293). -/
structure Model where
  /-- The adjustment cost function `C`. -/
  C : ℝ → ℝ
  /-- The depreciation rate `δ`. -/
  δ : ℝ
  /-- The discount factor `ρ`. -/
  ρ : ℝ
  /-- The utility curvature `γ`. -/
  γ : ℝ
  /-- The spillover strength `β`. -/
  β : ℝ
  /-- The copying weight `α`. -/
  α : ℝ → ℝ
  differentiableOn_C : DifferentiableOn ℝ C (Ioi 0)
  differentiableOn_deriv_C : DifferentiableOn ℝ (deriv C) (Ioi 0)
  deriv_C_pos : ∀ x, 0 < x → 0 < deriv C x
  deriv_deriv_C_pos : ∀ x, 0 < x → 0 < deriv (deriv C) x
  δ_pos : 0 < δ
  δ_lt_one : δ < 1
  C_one_sub_δ : C (1 - δ) = 0
  ρ_pos : 0 < ρ
  ρ_lt_one : ρ < 1
  γ_pos : 0 < γ
  β_pos : 0 < β
  α_pos : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < α z
  continuousOn_α : ContinuousOn α (Ioc 0 1)
  bddAbove_α : BddAbove (α '' Ioc 0 1)

namespace Model

variable (M : Model)

/-- **Steady-state growth function.** In the growth model with copying from leaders, for a growth
factor $x > 0$ with $C(x) < 1$,
$$\Psi(x) = \Bigl[\frac1\rho\, x^{(1 + \beta)(\gamma - 1)} - 1\Bigr]\, \frac{x\, C'(x)}{1 - C(x)}.$$

Source: J. Eeckhout and B. Jovanovic, "Knowledge spillovers and inequality", American Economic
Review 92(5) (2002), 1290–1307 (the version read: the typeset journal article): Section III.A,
(15) (p. 1294). -/
def growthFunction (x : ℝ) : ℝ :=
  (x ^ ((1 + M.β) * (M.γ - 1)) / M.ρ - 1) * (x * deriv M.C x / (1 - M.C x))

/-- **Steady-state equilibrium of the growth model with copying from leaders.** In the growth
model with copying from leaders, a steady-state equilibrium consists of scalars $x > 1 - \delta$
with $C(x) < 1$, $z_m \in [0, 1]$ and $\varepsilon \in [0, 1)$ and a density $h$ on $[0, 1]$ such
that $1 - \varepsilon = \Psi(x)$,
$$h(z) = \frac{\varepsilon\, z^{-1 - \varepsilon/\beta}}{\beta\, \alpha(z)} \quad
(z_m \le z \le 1), \qquad h(z) = 0 \quad (0 \le z < z_m), \qquad \int_{z_m}^1 h(z)\, dz = 1.$$

Source's version: the source's Definition 1 asks for (13), $1 - \varepsilon = \Psi(x)$, with
$\Psi$ as in (15); here $x$ is also required to satisfy $C(x) < 1$, where $\Psi$ is defined.

Source: J. Eeckhout and B. Jovanovic, "Knowledge spillovers and inequality", American Economic
Review 92(5) (2002), 1290–1307 (the version read: the typeset journal article): Section III,
Definition 1 with (13) (p. 1294), (19) and (20) (p. 1295). -/
structure IsEquilibrium (x zm ε : ℝ) (h : ℝ → ℝ) : Prop where
  one_sub_δ_lt : 1 - M.δ < x
  C_lt_one : M.C x < 1
  zm_nonneg : 0 ≤ zm
  zm_le_one : zm ≤ 1
  ε_nonneg : 0 ≤ ε
  ε_lt_one : ε < 1
  one_sub_ε : 1 - ε = M.growthFunction x
  density_eq : ∀ z ∈ Icc zm 1, h z = ε * z ^ (-1 - ε / M.β) / (M.β * M.α z)
  density_zero : ∀ z ∈ Ico 0 zm, h z = 0
  integral_density : ∫ z in zm..1, h z = 1

end Model

/-- **Percentile of the equilibrium distribution.** For a density $h$ with support in
$[z_m, 1]$ and $p \in [0, 1)$, a $p$-th percentile of $h$ is a point $z \in [z_m, 1]$ with
$\int_z^1 h(s)\, ds = 1 - p$.

Source's version: the source defines $z^p$ as the solution of $p = H(z)$, for the distribution
function $H$ of $h$, and notes that $z^0 = z_m$; here the solution is sought in $[z_m, 1]$.

Source: J. Eeckhout and B. Jovanovic, "Knowledge spillovers and inequality", American Economic
Review 92(5) (2002), 1290–1307 (the version read: the typeset journal article): Section IV.A,
(22) (p. 1296). -/
def IsPercentile (zm : ℝ) (h : ℝ → ℝ) (p z : ℝ) : Prop :=
  zm ≤ z ∧ z ≤ 1 ∧ ∫ s in z..1, h s = 1 - p

-- The source's `Φ(a, z) = a ∫_z^1 s^(-1-a) / α(s) ds` of (22), with `a = ε / β`.
def tailIntegral (α : ℝ → ℝ) (a z : ℝ) : ℝ :=
  a * ∫ s in z..1, s ^ (-1 - a) / α s

-- The `p`-th percentile for `a = ε / β`: a `z ∈ (0, 1]` with `tailIntegral α a z = 1 - p`, which
-- exists and is unique for `a > 0`, `p ∈ [0, 1)` and `α` as in `Model`.
def percentile (α : ℝ → ℝ) (a p : ℝ) : ℝ :=
  Classical.epsilon fun z => z ∈ Ioc (0 : ℝ) 1 ∧ tailIntegral α a z = 1 - p

/-! ### The steady-state growth function -/

/-- **The steady-state growth function is increasing.** In the growth model with copying from
leaders, suppose $\gamma \ge 1$. Then $\Psi$ is strictly increasing on every set of growth
factors $x > 0$ on which $C(x) < 1$ and $x^{(1 + \beta)(\gamma - 1)} > \rho$, in particular on
every interval of such growth factors.

Source's version: Eeckhout and Jovanovic state that $\Psi$ is strictly increasing for
$\gamma \ge 1$; their proof works where $\frac1\rho x^{(1 + \beta)(\gamma - 1)} > 1$. The proof
is derived here.

Source: J. Eeckhout and B. Jovanovic, "Knowledge spillovers and inequality", American Economic
Review 92(5) (2002), 1290–1307 (the version read: the typeset journal article): Section III.A,
Lemma 1 (p. 1294), and its proof in the Appendix (p. 1306). -/
theorem Model.strictMonoOn_growthFunction (M : Model) (hγ : 1 ≤ M.γ) {s : Set ℝ}
    (hsub : s ⊆ {x | 0 < x ∧ M.C x < 1 ∧ M.ρ < x ^ ((1 + M.β) * (M.γ - 1))}) :
    StrictMonoOn M.growthFunction s := by
  have he : 0 ≤ (1 + M.β) * (M.γ - 1) :=
    mul_nonneg (by linarith [M.β_pos]) (by linarith)
  have hC : StrictMonoOn M.C (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) M.differentiableOn_C.continuousOn
      (fun x hx => M.deriv_C_pos x (by simpa using hx))
  have hC' : StrictMonoOn (deriv M.C) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) M.differentiableOn_deriv_C.continuousOn
      (fun x hx => M.deriv_deriv_C_pos x (by simpa using hx))
  intro x hx y hy hxy
  obtain ⟨hx0, hCx, hρx⟩ := hsub hx
  obtain ⟨hy0, hCy, hρy⟩ := hsub hy
  have hρ := M.ρ_pos
  have hPy : 0 < y ^ ((1 + M.β) * (M.γ - 1)) / M.ρ - 1 := by
    rw [sub_pos, one_lt_div hρ]; exact hρy
  have hPle : x ^ ((1 + M.β) * (M.γ - 1)) / M.ρ - 1 ≤ y ^ ((1 + M.β) * (M.γ - 1)) / M.ρ - 1 := by
    have := Real.rpow_le_rpow hx0.le hxy.le he
    gcongr
  have hdx := M.deriv_C_pos x hx0
  have hdy := M.deriv_C_pos y hy0
  have hd : deriv M.C x < deriv M.C y := hC' hx0 hy0 hxy
  have hCxy : M.C x < M.C y := hC hx0 hy0 hxy
  have hQx : 0 < x * deriv M.C x / (1 - M.C x) := div_pos (mul_pos hx0 hdx) (by linarith)
  have hnum : x * deriv M.C x < y * deriv M.C y :=
    (mul_lt_mul_of_pos_right hxy hdx).trans (mul_lt_mul_of_pos_left hd hy0)
  have hQ : x * deriv M.C x / (1 - M.C x) < y * deriv M.C y / (1 - M.C y) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have h1 : 0 < x * deriv M.C x := mul_pos hx0 hdx
    nlinarith
  change (x ^ ((1 + M.β) * (M.γ - 1)) / M.ρ - 1) * (x * deriv M.C x / (1 - M.C x)) <
    (y ^ ((1 + M.β) * (M.γ - 1)) / M.ρ - 1) * (y * deriv M.C y / (1 - M.C y))
  calc _ ≤ (y ^ ((1 + M.β) * (M.γ - 1)) / M.ρ - 1) * (x * deriv M.C x / (1 - M.C x)) :=
        mul_le_mul_of_nonneg_right hPle hQx.le
    _ < _ := mul_lt_mul_of_pos_left hQ hPy

/-! ### The tail integral and the percentiles -/

section Percentile

variable {α : ℝ → ℝ}

private lemma continuousOn_integrand (hα : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < α z)
    (hαc : ContinuousOn α (Ioc 0 1)) (a : ℝ) :
    ContinuousOn (fun s => s ^ (-1 - a) / α s) (Ioc 0 1) :=
  (continuousOn_id.rpow_const (fun s (hs : s ∈ Ioc (0 : ℝ) 1) => Or.inl hs.1.ne')).div hαc
    (fun s hs => (hα s hs).ne')

private lemma integrand_pos (hα : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < α z) (a : ℝ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : 0 < s ^ (-1 - a) / α s :=
  div_pos (Real.rpow_pos_of_pos hs.1 _) (hα s hs)

private lemma Icc_subset {z : ℝ} (hz : 0 < z) : Icc z 1 ⊆ Ioc (0 : ℝ) 1 :=
  fun _ hs => ⟨hz.trans_le hs.1, hs.2⟩

private lemma intervalIntegrable_integrand (hα : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < α z)
    (hαc : ContinuousOn α (Ioc 0 1)) (a : ℝ) {z w : ℝ} (hz : 0 < z) (hzw : z ≤ w)
    (hw : w ≤ 1) : IntervalIntegrable (fun s => s ^ (-1 - a) / α s) volume z w := by
  refine ((continuousOn_integrand hα hαc a).mono ?_).intervalIntegrable
  rw [uIcc_of_le hzw]
  exact fun s hs => ⟨hz.trans_le hs.1, hs.2.trans hw⟩

private lemma tailIntegral_one (α : ℝ → ℝ) (a : ℝ) : tailIntegral α a 1 = 0 := by
  simp [tailIntegral]

private lemma tailIntegral_strictAntiOn (hα : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < α z)
    (hαc : ContinuousOn α (Ioc 0 1)) {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (tailIntegral α a) (Ioc 0 1) := by
  intro z hz w hw hzw
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_integrand hα hαc a hz.1 hzw.le hw.2)
    (intervalIntegrable_integrand hα hαc a (hz.1.trans hzw) hw.2 le_rfl)
  have hpos : 0 < ∫ s in z..w, s ^ (-1 - a) / α s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_integrand hα hαc a hz.1 hzw.le hw.2)
      (fun s hs => integrand_pos hα a ⟨hz.1.trans hs.1, hs.2.le.trans hw.2⟩) hzw
  simp only [tailIntegral]
  rw [← hsplit]
  nlinarith

private lemma continuousOn_tailIntegral (hα : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < α z)
    (hαc : ContinuousOn α (Ioc 0 1)) (a : ℝ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ContinuousOn (tailIntegral α a) (Icc c 1) := by
  have hint : IntegrableOn (fun s => s ^ (-1 - a) / α s) (uIcc c 1) := by
    rw [uIcc_of_le hc1]
    exact ((continuousOn_integrand hα hαc a).mono (Icc_subset hc)).integrableOn_Icc
  have := intervalIntegral.continuousOn_primitive_interval_left hint
  rw [uIcc_of_le hc1] at this
  exact continuousOn_const.mul this

private lemma tailIntegral_ge (hα : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < α z)
    (hαc : ContinuousOn α (Ioc 0 1)) (hαb : BddAbove (α '' Ioc 0 1)) {a : ℝ} (ha : 0 < a)
    {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    (z ^ (-a) - 1) / sSup (α '' Ioc 0 1) ≤ tailIntegral α a z := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hA : 0 < sSup (α '' Ioc 0 1) :=
    (hα 1 h1).trans_le (le_csSup hαb (mem_image_of_mem α h1))
  have hαA : ∀ s ∈ Ioc (0 : ℝ) 1, α s ≤ sSup (α '' Ioc 0 1) :=
    fun s hs => le_csSup hαb (mem_image_of_mem α hs)
  have hmono : ∫ s in z..1, s ^ (-1 - a) / sSup (α '' Ioc 0 1) ≤
      ∫ s in z..1, s ^ (-1 - a) / α s := by
    refine intervalIntegral.integral_mono_on hz.2 ?_
      (intervalIntegrable_integrand hα hαc a hz.1 hz.2 le_rfl) ?_
    · exact ((continuousOn_id.rpow_const fun s (hs : s ∈ Icc z 1) =>
        Or.inl (hz.1.trans_le hs.1).ne').div_const _).intervalIntegrable_of_Icc hz.2
    · intro s hs
      have hs' : s ∈ Ioc (0 : ℝ) 1 := Icc_subset hz.1 hs
      exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hs'.1 _).le (hα s hs') (hαA s hs')
  have hcalc : ∫ s in z..1, s ^ (-1 - a) / sSup (α '' Ioc 0 1) =
      (z ^ (-a) - 1) / (a * sSup (α '' Ioc 0 1)) := by
    rw [intervalIntegral.integral_div, integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
    · rw [show -1 - a + 1 = -a by ring, Real.one_rpow]
      field_simp
      ring
    · rw [uIcc_of_le hz.2]
      exact fun h0 => (lt_irrefl 0) (hz.1.trans_le h0.1)
  calc (z ^ (-a) - 1) / sSup (α '' Ioc 0 1)
      = a * ((z ^ (-a) - 1) / (a * sSup (α '' Ioc 0 1))) := by field_simp
    _ = a * ∫ s in z..1, s ^ (-1 - a) / sSup (α '' Ioc 0 1) := by rw [hcalc]
    _ ≤ tailIntegral α a z := mul_le_mul_of_nonneg_left hmono ha.le

private lemma exists_tailIntegral_eq (hα : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < α z)
    (hαc : ContinuousOn α (Ioc 0 1)) (hαb : BddAbove (α '' Ioc 0 1)) {a t : ℝ} (ha : 0 < a)
    (ht : 0 ≤ t) : ∃ z ∈ Ioc (0 : ℝ) 1, tailIntegral α a z = t := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hA : 0 < sSup (α '' Ioc 0 1) :=
    (hα 1 h1).trans_le (le_csSup hαb (mem_image_of_mem α h1))
  set c := (1 + t * sSup (α '' Ioc 0 1)) ^ (-1 / a) with hc
  have hbase : 1 ≤ 1 + t * sSup (α '' Ioc 0 1) := by nlinarith
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by linarith) _
  have hc1 : c ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (div_nonpos_of_nonpos_of_nonneg (by norm_num) ha.le)
  have hcz : c ^ (-a) = 1 + t * sSup (α '' Ioc 0 1) := by
    rw [hc, ← Real.rpow_mul (by linarith)]
    rw [show -1 / a * -a = 1 by field_simp, Real.rpow_one]
  have hge : t ≤ tailIntegral α a c := by
    have := tailIntegral_ge hα hαc hαb ha ⟨hc0, hc1⟩
    rwa [hcz, add_sub_cancel_left, mul_div_assoc, div_self hA.ne', mul_one] at this
  obtain ⟨z, hz, hzt⟩ := intermediate_value_Icc' hc1 (continuousOn_tailIntegral hα hαc a hc0 hc1)
    ⟨by rw [tailIntegral_one]; exact ht, hge⟩
  exact ⟨z, ⟨hc0.trans_le hz.1, hz.2⟩, hzt⟩

private lemma percentile_spec (hα : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < α z)
    (hαc : ContinuousOn α (Ioc 0 1)) (hαb : BddAbove (α '' Ioc 0 1)) {a p : ℝ} (ha : 0 < a)
    (hp : p < 1) :
    percentile α a p ∈ Ioc (0 : ℝ) 1 ∧ tailIntegral α a (percentile α a p) = 1 - p := by
  obtain ⟨z, hz⟩ := exists_tailIntegral_eq hα hαc hαb ha (t := 1 - p) (by linarith)
  exact Classical.epsilon_spec (p := fun w => w ∈ Ioc (0 : ℝ) 1 ∧ tailIntegral α a w = 1 - p)
    ⟨z, hz⟩

private lemma eq_percentile (hα : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < α z)
    (hαc : ContinuousOn α (Ioc 0 1)) (hαb : BddAbove (α '' Ioc 0 1)) {a p z : ℝ} (ha : 0 < a)
    (hp : p < 1) (hz : z ∈ Ioc (0 : ℝ) 1) (hzt : tailIntegral α a z = 1 - p) :
    z = percentile α a p := by
  have hs := percentile_spec hα hαc hαb ha hp
  exact (tailIntegral_strictAntiOn hα hαc ha).injOn hz hs.1 (hzt.trans hs.2.symm)

private lemma percentile_lt_one (hα : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < α z)
    (hαc : ContinuousOn α (Ioc 0 1)) (hαb : BddAbove (α '' Ioc 0 1)) {a p : ℝ} (ha : 0 < a)
    (hp : p < 1) : percentile α a p < 1 := by
  have hs := percentile_spec hα hαc hαb ha hp
  refine lt_of_le_of_ne hs.1.2 fun h1 => ?_
  have := hs.2
  rw [h1, tailIntegral_one] at this
  linarith

private lemma tailIntegral_lt_of_lt (hα : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < α z)
    (hαc : ContinuousOn α (Ioc 0 1)) {a b z : ℝ} (ha : 0 < a) (hab : a < b) (hz : 0 < z)
    (hz1 : z < 1) : tailIntegral α a z < tailIntegral α b z := by
  simp only [tailIntegral]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hb : 0 < b := ha.trans hab
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hz1
    (continuousOn_const.mul ((continuousOn_integrand hα hαc a).mono (Icc_subset hz)))
    (continuousOn_const.mul ((continuousOn_integrand hα hαc b).mono (Icc_subset hz))) ?_ ?_
  · intro s hs
    have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hz.trans hs.1, hs.2⟩
    have hpow : s ^ (-1 - a) ≤ s ^ (-1 - b) :=
      Real.rpow_le_rpow_of_exponent_ge hs'.1 hs'.2 (by linarith)
    have hdiv : s ^ (-1 - a) / α s ≤ s ^ (-1 - b) / α s :=
      div_le_div_of_nonneg_right hpow (hα s hs').le
    exact mul_le_mul hab.le hdiv (integrand_pos hα a hs').le hb.le
  · refine ⟨1, ⟨hz1.le, le_rfl⟩, ?_⟩
    simp only [Real.one_rpow]
    exact mul_lt_mul_of_pos_right hab (div_pos one_pos (hα 1 ⟨one_pos, le_rfl⟩))

private lemma percentile_strictMonoOn (hα : ∀ z ∈ Ioc (0 : ℝ) 1, 0 < α z)
    (hαc : ContinuousOn α (Ioc 0 1)) (hαb : BddAbove (α '' Ioc 0 1)) {p : ℝ} (hp : p < 1) :
    StrictMonoOn (fun a => percentile α a p) (Ioi 0) := by
  intro a ha b hb hab
  have hsa := percentile_spec hα hαc hαb ha hp
  have hsb := percentile_spec hα hαc hαb hb hp
  have hlt := tailIntegral_lt_of_lt hα hαc ha hab hsa.1.1 (percentile_lt_one hα hαc hαb ha hp)
  rw [hsa.2] at hlt
  by_contra hle
  have hle' : percentile α b p ≤ percentile α a p := not_lt.mp hle
  rcases hle'.lt_or_eq with hle | heq
  · have := tailIntegral_strictAntiOn hα hαc hb hsb.1 hsa.1 hle
    rw [hsb.2] at this
    linarith
  · have := hsb.2
    rw [heq] at this
    linarith

end Percentile

/-! ### The equilibrium distribution -/

namespace Model.IsEquilibrium

variable {M : Model} {x zm ε : ℝ} {h : ℝ → ℝ}

private lemma density_eq_mul (he : M.IsEquilibrium x zm ε h) {z : ℝ} (hz : z ∈ Icc zm 1) :
    h z = ε / M.β * (z ^ (-1 - ε / M.β) / M.α z) := by
  rw [he.density_eq z hz, div_mul_div_comm]

private lemma zm_pos (he : M.IsEquilibrium x zm ε h) (hε : 0 < ε) : 0 < zm := by
  rcases he.zm_nonneg.lt_or_eq with h0 | h0
  · exact h0
  exfalso
  have ha : 0 < ε / M.β := div_pos hε M.β_pos
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hA : 0 < sSup (M.α '' Ioc 0 1) :=
    (M.α_pos 1 h1).trans_le (le_csSup M.bddAbove_α (mem_image_of_mem M.α h1))
  have hint : IntervalIntegrable h volume zm 1 := by
    by_contra hni
    have := intervalIntegral.integral_undef hni
    rw [he.integral_density] at this
    norm_num at this
  rw [← h0] at hint
  have hI : IntegrableOn h (Ioo 0 1) := hint.1.mono_set Ioo_subset_Ioc_self
  have hpow : IntegrableOn (fun s : ℝ => s ^ (-1 - ε / M.β)) (Ioo 0 1) := by
    refine (hI.const_mul (sSup (M.α '' Ioc 0 1) / (ε / M.β))).mono'
      ((continuousOn_id.rpow_const fun s (hs : s ∈ Ioo (0 : ℝ) 1) =>
        Or.inl hs.1.ne').aestronglyMeasurable measurableSet_Ioo) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have hαs := M.α_pos s hs'
    have hαA : M.α s ≤ sSup (M.α '' Ioc 0 1) := le_csSup M.bddAbove_α (mem_image_of_mem M.α hs')
    have hpos : 0 < s ^ (-1 - ε / M.β) := Real.rpow_pos_of_pos hs.1 _
    have hβ0 := M.β_pos.ne'
    rw [density_eq_mul he ⟨h0 ▸ hs.1.le, hs.2.le⟩, Real.norm_eq_abs, abs_of_pos hpos]
    rw [show sSup (M.α '' Ioc 0 1) / (ε / M.β) * (ε / M.β * (s ^ (-1 - ε / M.β) / M.α s)) =
      sSup (M.α '' Ioc 0 1) * s ^ (-1 - ε / M.β) / M.α s by field_simp]
    rw [le_div_iff₀ hαs]
    nlinarith
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at hpow
  linarith

private lemma integral_eq_tailIntegral (he : M.IsEquilibrium x zm ε h) {z : ℝ}
    (hz : z ∈ Icc zm 1) : ∫ s in z..1, h s = tailIntegral M.α (ε / M.β) z := by
  simp only [tailIntegral]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hz.2] at hs
  exact density_eq_mul he ⟨hz.1.trans hs.1, hs.2⟩

/-- **Equilibrium percentiles rise with the ratio of elasticity to spillovers.** In the growth
model with copying from leaders, let $\varepsilon \in (0, 1)$, let $(x, z_m, \varepsilon, h)$ be a
steady-state equilibrium, put $a = \varepsilon/\beta$, and let $z^p(a)$ be the solution
$z \in (0, 1]$ of $a \int_z^1 s^{-1 - a}/\alpha(s)\, ds = 1 - p$. Then:
1. $a \int_{z_m}^1 z^{-1 - a}/\alpha(z)\, dz = 1$;
2. for every $p \in [0, 1)$, $z^p(a)$ is the only $p$-th percentile of $h$; $z_m = z^0(a)$; and
   $z^p$ is strictly increasing in $a > 0$;
3. for every $p \in [0, 1)$, the percentile $z^p(\varepsilon/\beta')$ is strictly decreasing in
   $\beta' > 0$, and $z^p(\varepsilon'/\beta)$ is strictly increasing in $\varepsilon' \in (0, 1)$.

Source's version: Eeckhout and Jovanovic derive (21) from (19) and (20), write the percentile
condition (22) as $\Phi(\varepsilon/\beta, z) = 1 - p$, and obtain
$\partial z^p/\partial(\varepsilon/\beta) = -\Phi_1/\Phi_2 > 0$, which gives
$\partial z^p/\partial \beta < 0$ (Proposition 1) and $\partial z^p/\partial \varepsilon > 0$
(Proposition 3, which also states that growth falls as $\varepsilon$ rises). The proofs are
derived here.

Source: J. Eeckhout and B. Jovanovic, "Knowledge spillovers and inequality", American Economic
Review 92(5) (2002), 1290–1307 (the version read: the typeset journal article): Section III.C,
(21), and Section IV.A, (22), Proposition 1 and Proposition 3 (p. 1296). -/
theorem percentile_strictMono (he : M.IsEquilibrium x zm ε h) (hε : 0 < ε) :
    ε / M.β * ∫ z in zm..1, z ^ (-1 - ε / M.β) / M.α z = 1 ∧
    (∀ p ∈ Ico (0 : ℝ) 1, ∀ z, IsPercentile zm h p z ↔ z = percentile M.α (ε / M.β) p) ∧
    zm = percentile M.α (ε / M.β) 0 ∧
    (∀ p ∈ Ico (0 : ℝ) 1, StrictMonoOn (fun a => percentile M.α a p) (Ioi 0)) ∧
    (∀ p ∈ Ico (0 : ℝ) 1, StrictAntiOn (fun β' => percentile M.α (ε / β') p) (Ioi 0)) ∧
    (∀ p ∈ Ico (0 : ℝ) 1, StrictMonoOn (fun ε' => percentile M.α (ε' / M.β) p) (Ioo 0 1)) := by
  have hαp := M.α_pos
  have hαc := M.continuousOn_α
  have hαb := M.bddAbove_α
  have ha : 0 < ε / M.β := div_pos hε M.β_pos
  have hzm := zm_pos he hε
  have htail : tailIntegral M.α (ε / M.β) zm = 1 := by
    rw [← integral_eq_tailIntegral he ⟨le_rfl, he.zm_le_one⟩, he.integral_density]
  have hiff : ∀ p ∈ Ico (0 : ℝ) 1, ∀ z, IsPercentile zm h p z ↔
      z = percentile M.α (ε / M.β) p := by
    intro p hp z
    constructor
    · rintro ⟨hz1, hz2, hz3⟩
      rw [integral_eq_tailIntegral he ⟨hz1, hz2⟩] at hz3
      exact eq_percentile hαp hαc hαb ha hp.2 ⟨hzm.trans_le hz1, hz2⟩ hz3
    · rintro rfl
      have hs := percentile_spec hαp hαc hαb ha hp.2
      have hle : zm ≤ percentile M.α (ε / M.β) p := by
        by_contra hlt
        have := tailIntegral_strictAntiOn hαp hαc ha hs.1 ⟨hzm, he.zm_le_one⟩ (not_le.mp hlt)
        rw [hs.2, htail] at this
        linarith [hp.1]
      refine ⟨hle, hs.1.2, ?_⟩
      rw [integral_eq_tailIntegral he ⟨hle, hs.1.2⟩, hs.2]
  refine ⟨htail, hiff, ?_, fun p hp => percentile_strictMonoOn hαp hαc hαb hp.2, ?_, ?_⟩
  · refine (hiff 0 ⟨le_rfl, one_pos⟩ zm).1 ⟨le_rfl, he.zm_le_one, ?_⟩
    rw [he.integral_density]
    norm_num
  · intro p hp β₁ hβ₁ β₂ hβ₂ hβ
    exact percentile_strictMonoOn hαp hαc hαb hp.2 (div_pos hε hβ₂) (div_pos hε hβ₁)
      (div_lt_div_of_pos_left hε hβ₁ hβ)
  · intro p hp ε₁ hε₁ ε₂ hε₂ hεε
    exact percentile_strictMonoOn hαp hαc hαb hp.2 (div_pos hε₁.1 M.β_pos)
      (div_pos hε₂.1 M.β_pos) (div_lt_div_of_pos_right hεε M.β_pos)

end Model.IsEquilibrium

/-- **Vanishing spillovers give equality.** In the growth model with copying from leaders, fix
$\varepsilon \in (0, 1)$, and for $\beta > 0$ let $z_m(\beta) = z^0(\varepsilon/\beta)$ be the lower
end of the support of the equilibrium distribution, given by the percentile result. Then
$z_m(\beta) \to 1$ as $\beta \to 0$.

The bound $\varepsilon < 1$ is not used; it is kept because the source's Definition 1 takes
$\varepsilon \in [0, 1)$.

Source's version: Eeckhout and Jovanovic state this for fixed $\varepsilon$ and bounded $\alpha$,
from (22). The proof is derived here, from the bound
$z_m(\beta) \ge (1 + \alpha_{\max})^{-\beta/\varepsilon}$ for $\alpha_{\max} = \sup \alpha$.

Source: J. Eeckhout and B. Jovanovic, "Knowledge spillovers and inequality", American Economic
Review 92(5) (2002), 1290–1307 (the version read: the typeset journal article): Section IV.A,
Proposition 2 (p. 1296). -/
theorem tendsto_percentile_zero (M : Model) {ε : ℝ} (hε : 0 < ε) (_hε1 : ε < 1) :
    Tendsto (fun β => percentile M.α (ε / β) 0) (𝓝[>] 0) (𝓝 1) := by
  have hαp := M.α_pos
  have hαc := M.continuousOn_α
  have hαb := M.bddAbove_α
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  set A := sSup (M.α '' Ioc 0 1) with hAdef
  have hA : 0 < A := (hαp 1 h1).trans_le (le_csSup hαb (mem_image_of_mem M.α h1))
  -- the lower bound `(1 + A)^(-β/ε)` tends to `1`
  have hlow : Tendsto (fun β : ℝ => (1 + A) ^ (-β / ε)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Tendsto (fun β : ℝ => -β / ε) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_neg.div_const ε).tendsto 0)
    have := ((Real.continuousAt_const_rpow (by linarith : (1 + A) ≠ 0)).tendsto.comp hc)
    rw [Real.rpow_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    have ha : 0 < ε / β := div_pos hε hβ
    have hs := percentile_spec hαp hαc hαb ha (zero_lt_one : (0 : ℝ) < 1)
    set z := percentile M.α (ε / β) 0
    have hge := tailIntegral_ge hαp hαc hαb ha hs.1
    rw [hs.2, sub_zero, div_le_iff₀ hA] at hge
    have hzpow : z ^ (-(ε / β)) ≤ 1 + A := by linarith
    have hz0 := hs.1.1
    have hβ0 := hβ.ne'
    have := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hz0 _) hzpow
      (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hβ hε).le : -β / ε ≤ 0)
    rwa [← Real.rpow_mul hz0.le, show -(ε / β) * (-β / ε) = 1 by field_simp,
      Real.rpow_one] at this
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    exact (percentile_spec hαp hαc hαb (div_pos hε hβ) zero_lt_one).1.2

end

end Domains.Economics.KnowledgeSpillovers
