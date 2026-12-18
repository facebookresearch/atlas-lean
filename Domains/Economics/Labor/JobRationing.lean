/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Job rationing with rigid wages

A unit labor force is matched to firms by a matching function with job-finding probability
`f(θ)` at tightness `θ`, and employment and tightness lie on the Beveridge curve. In four static
models (Nash wages, Stole–Zwiebel wages, and a rigid wage `w₀ a^γ` with constant or diminishing
returns to labor), the firms' first-order condition equates a gross marginal profit to the
marginal recruiting expense `c κ / q(θ)`. In the model with a rigid wage and diminishing returns,
when technology `a` is low, employment tends, as the recruiting cost `c` tends to `0`, to the
level `N^R(a) < 1` at which the marginal product of labor equals the wage: jobs are rationed.

## Main definitions

* `Environment`: the matching function, the job-destruction probability and the discount factor.
* `Environment.beveridge`: the Beveridge curve.
* `Model`: the four models and their parameters.
* `Environment.IsEquilibrium`: the static equilibrium conditions.
* `EquilibriumPath`, `EquilibriumPath.IsRationed`, `EquilibriumPath.rationingUnemployment`,
  `EquilibriumPath.frictionalUnemployment`: equilibria indexed by the recruiting cost, and job
  rationing as the recruiting cost tends to `0`.

## Main results

* `Environment.beveridge_increases_from_zero_to_one`: the Beveridge curve increases continuously
  from `0` to `1`.
* `Environment.kappa_mem`: `κ ∈ (0, 1)`.
* `Environment.rationing_limit`: in the rationing model, employment tends to `N^R(a)` as the
  recruiting cost tends to `0`.

The other declarations are helpers, each with a `--` comment: the vacancy-filling probability
`Environment.vacancyFilling`, the factor `Environment.kappa`, the parameter ranges
`Model.Admissible`, the frictionless employment and threshold `rationingEmployment` and
`rationingThreshold`, and the properties `Environment.strictMonoOn_beveridge`,
`Environment.continuousOn_beveridge`, `Environment.tendsto_beveridge_zero`,
`Environment.tendsto_beveridge_atTop`, `Environment.strictMonoOn_f`, `Environment.f_pos`,
`Environment.f_lt_one` and `Environment.beveridge_mem`.

## Implementation notes

The equilibrium conditions are stated for tightness `θ` and employment `N` directly, with the
parameter ranges of each model and `a > 0`, `c > 0`, `θ > 0` part of the conditions; the Beveridge
curve and `q` are defined for `θ > 0`. Equilibria are not assumed unique: an `EquilibriumPath`
chooses one for every recruiting cost `c > 0`, and the limit theorem holds for every choice. In the
rationing model, employment stays below `N^R(a)` because the recruiting expense is positive. For
small `c`, employment below `N^R(a) - ε` would keep tightness below a bound and the vacancy-filling
probability above a positive bound, and the recruiting expense, of order `c`, could not cover the
gap between the marginal product and the wage.

## References

* P. Michaillat, *Do Matching Frictions Explain Unemployment? Not in Bad Times*, American
  Economic Review 102(4) (2012), 1721–1750, read as posted on the author's site with its online
  appendix: Sections I–III, Proposition 4 and its proof in Online Appendix A1.
-/

@[expose] public section

open Filter Topology Set

namespace MathlibExt.Economics.JobRationing

/-- A unit labor force is matched to firms by a constant-returns matching function, which stands
here through the probabilities it gives: at tightness $\theta$, the job-finding probability is
$f(\theta)$ and the vacancy-filling probability is $q(\theta) = f(\theta)/\theta$, where $f$ is
continuously differentiable on $[0, \infty)$ with $f' > 0$, $f(0) = 0$ and $f(\theta) \to 1$ as
$\theta \to \infty$, and $q$ is continuously differentiable, positive and nonincreasing on
$(0, \infty)$. Jobs are destroyed with probability $s \in (0, 1)$ each period, and the discount
factor is $\delta \in (0, 1)$.

Source: introduced here, for the labor market of P. Michaillat, "Do Matching Frictions Explain
Unemployment? Not in Bad Times", *American Economic Review* 102(4) (2012), 1721–1750, read as
posted on the author's site: Section I.A, which is stated there for a constant-returns matching
function $h(u, v)$, differentiable and increasing in both arguments with
$h(u, v) \le \min(u, v)$, with $f(\theta) = h(1, \theta)$ and $q(\theta) = h(1/\theta, 1)$. -/
structure Environment where
  /-- The job-finding probability as a function of tightness. -/
  f : ℝ → ℝ
  /-- The job-destruction probability. -/
  s : ℝ
  /-- The discount factor. -/
  δ : ℝ
  /-- `f` is continuously differentiable on `[0, ∞)`. -/
  contDiffOn_f : ContDiffOn ℝ 1 f (Ici 0)
  /-- `f' > 0` on `[0, ∞)`. -/
  derivWithin_f_pos : ∀ θ ∈ Ici (0 : ℝ), 0 < derivWithin f (Ici 0) θ
  /-- `f(0) = 0`. -/
  f_zero : f 0 = 0
  /-- `f(θ) → 1` as `θ → ∞`. -/
  tendsto_f : Tendsto f atTop (𝓝 1)
  /-- `q(θ) = f(θ)/θ` is continuously differentiable on `(0, ∞)`. -/
  contDiffOn_q : ContDiffOn ℝ 1 (fun θ => f θ / θ) (Ioi 0)
  /-- `q` is positive on `(0, ∞)`. -/
  q_pos : ∀ θ ∈ Ioi (0 : ℝ), 0 < f θ / θ
  /-- `q` is nonincreasing on `(0, ∞)`. -/
  antitoneOn_q : AntitoneOn (fun θ => f θ / θ) (Ioi 0)
  /-- `s ∈ (0, 1)`. -/
  s_mem : s ∈ Ioo (0 : ℝ) 1
  /-- `δ ∈ (0, 1)`. -/
  δ_mem : δ ∈ Ioo (0 : ℝ) 1

namespace Environment

variable (E : Environment)

-- The vacancy-filling probability `q(θ) = f(θ)/θ` at tightness `θ`.
noncomputable def vacancyFilling (θ : ℝ) : ℝ := E.f θ / θ

/-- The Beveridge curve: steady-state employment $N(\theta) = 1/\bigl((1 - s) + s/f(\theta)\bigr)$
at tightness $\theta > 0$, for job-finding probability $f$ and job-destruction probability $s$.

Source: P. Michaillat, "Do Matching Frictions Explain Unemployment? Not in Bad Times", *American
Economic Review* 102(4) (2012), 1721–1750, read as posted on the author's site: Section I.A,
the Beveridge curve (3). -/
noncomputable def beveridge (θ : ℝ) : ℝ := 1 / ((1 - E.s) + E.s / E.f θ)

-- The factor `κ = 1 - δ (1 - s)` of the recruiting expense.
noncomputable def kappa : ℝ := 1 - E.δ * (1 - E.s)

end Environment

/-- The four static models and their parameters: MP, with output $a N$ and Nash wages with
worker share $\beta$; SZ, with output $a N^\alpha$ and Stole–Zwiebel wages with worker share
$\beta$; MPR, with output $a N$ and the rigid wage $w_0 a^\gamma$; and the rationing model, with
output $a N^\alpha$ and the rigid wage $w_0 a^\gamma$.

Source: P. Michaillat, "Do Matching Frictions Explain Unemployment? Not in Bad Times", *American
Economic Review* 102(4) (2012), 1721–1750, read as posted on the author's site: Section II,
Assumptions 1–5, and Section III, the model with diminishing returns and a rigid wage. -/
inductive Model where
  /-- MP, with worker share `β`. -/
  | mp (β : ℝ)
  /-- SZ, with returns `α` and worker share `β`. -/
  | sz (α β : ℝ)
  /-- MPR, with the rigid wage `w₀ a^γ`. -/
  | mpr (w₀ γ : ℝ)
  /-- The rationing model, with returns `α` and the rigid wage `w₀ a^γ`. -/
  | rationing (α w₀ γ : ℝ)

-- The parameter ranges of the four models: `β ∈ (0, 1)` in MP; `α, β ∈ (0, 1)` in SZ; `w₀ > 0`
-- and `γ ∈ [0, 1)` in MPR; and `α ∈ (0, 1)`, `w₀ > 0` and `γ ∈ [0, 1)` in the rationing model.
def Model.Admissible : Model → Prop
  | .mp β => β ∈ Ioo 0 1
  | .sz α β => α ∈ Ioo 0 1 ∧ β ∈ Ioo 0 1
  | .mpr w₀ γ => 0 < w₀ ∧ γ ∈ Ico 0 1
  | .rationing α w₀ γ => α ∈ Ioo 0 1 ∧ 0 < w₀ ∧ γ ∈ Ico 0 1

namespace Environment

variable (E : Environment)

/-- **Static search equilibrium with recruiting costs.** In a matching environment with
job-finding probability $f$, vacancy-filling probability $q(\theta) = f(\theta)/\theta$,
job-destruction probability $s$ and discount factor $\delta$, write
$\kappa = 1 - \delta (1 - s)$. A vacancy costs $c\, a$ per period, where $a > 0$ is technology and
$c > 0$ the recruiting cost. Tightness $\theta > 0$ and employment $N$ form a static equilibrium
of a model when the model's parameters are in range, employment lies on the Beveridge curve
$N = 1/\bigl((1 - s) + s/f(\theta)\bigr)$, and the firms' first-order condition holds:
- in MP (worker share $\beta \in (0, 1)$):
  $1 - \beta = c \bigl( \kappa/q(\theta) + \delta (1 - s)\, \beta\, \theta \bigr)$;
- in SZ ($\alpha, \beta \in (0, 1)$):
  $\frac{1 - \beta}{1 - \beta (1 - \alpha)}\, \alpha N^{\alpha - 1} =
  c \bigl( \kappa/q(\theta) + \delta (1 - s)\, \beta\, \theta \bigr)$;
- in MPR ($w_0 > 0$, $\gamma \in [0, 1)$): $1 - w_0 a^{\gamma - 1} = c \kappa/q(\theta)$;
- in the rationing model ($\alpha \in (0, 1)$, $w_0 > 0$, $\gamma \in [0, 1)$):
  $\alpha N^{\alpha - 1} - w_0 a^{\gamma - 1} = c \kappa/q(\theta)$.

Source: P. Michaillat, "Do Matching Frictions Explain Unemployment? Not in Bad Times", *American
Economic Review* 102(4) (2012), 1721–1750, read as posted on the author's site with its online
appendix: Section I, the Beveridge curve (3) and the firm's first-order condition (7);
Section II, Assumptions 1–5 and the equilibrium conditions (10), (12) and (13); Section III,
condition (14). The source derives the static conditions from the first-order condition (7),
normalizing by technology. -/
def IsEquilibrium (m : Model) (a c θ N : ℝ) : Prop :=
  m.Admissible ∧ 0 < a ∧ 0 < c ∧ 0 < θ ∧ N = E.beveridge θ ∧
    match m with
    | .mp β =>
        1 - β = c * (E.kappa / E.vacancyFilling θ + E.δ * (1 - E.s) * β * θ)
    | .sz α β =>
        (1 - β) / (1 - β * (1 - α)) * α * N ^ (α - 1) =
          c * (E.kappa / E.vacancyFilling θ + E.δ * (1 - E.s) * β * θ)
    | .mpr w₀ γ => 1 - w₀ * a ^ (γ - 1) = c * E.kappa / E.vacancyFilling θ
    | .rationing α w₀ γ =>
        α * N ^ (α - 1) - w₀ * a ^ (γ - 1) = c * E.kappa / E.vacancyFilling θ

/-- An equilibrium path of a model at technology $a$: a choice, for every recruiting cost
$c > 0$, of an equilibrium tightness $\theta(c)$ and employment $N(c)$.

Source: introduced here, for the equilibria of P. Michaillat, "Do Matching Frictions Explain
Unemployment? Not in Bad Times", *American Economic Review* 102(4) (2012), 1721–1750, read as
posted on the author's site: Section III.A, which is stated there for the equilibrium employment
$n(a, c)$ and tightness $\theta(a, c)$ that the equilibrium conditions define implicitly. -/
structure EquilibriumPath (m : Model) (a : ℝ) where
  /-- The equilibrium tightness at recruiting cost `c`. -/
  θ : ℝ → ℝ
  /-- The equilibrium employment at recruiting cost `c`. -/
  N : ℝ → ℝ
  /-- Every `c > 0` gives an equilibrium. -/
  isEquilibrium : ∀ c, 0 < c → E.IsEquilibrium m a c (θ c) (N c)

variable {E} {m : Model} {a : ℝ}

/-- Jobs are rationed along an equilibrium path when equilibrium employment stays below $1$ as
the recruiting cost $c$ tends to $0$: some level $b < 1$ bounds employment $N(c)$ for every small
enough $c > 0$.

Source: introduced here, for the job rationing of P. Michaillat, "Do Matching Frictions Explain
Unemployment? Not in Bad Times", *American Economic Review* 102(4) (2012), 1721–1750, read as
posted on the author's site: Section III.A, after Proposition 4, which is stated there as the
limit of employment as $c \to 0$ being below $1$. -/
def EquilibriumPath.IsRationed (P : E.EquilibriumPath m a) : Prop :=
  ∃ b < 1, ∀ᶠ c in 𝓝[>] (0 : ℝ), P.N c ≤ b

/-- The rationing unemployment of an equilibrium path: the limit of unemployment $1 - N(c)$ as
the recruiting cost $c$ tends to $0$, when this limit exists; otherwise the definition gives an
unspecified real number.

Source: introduced here, for the rationing unemployment of P. Michaillat, "Do Matching Frictions
Explain Unemployment? Not in Bad Times", *American Economic Review* 102(4) (2012), 1721–1750, read
as posted on the author's site: Section III.A, (15), which is defined there as one minus the
frictionless employment $n^R(a)$ when $a < a^R$, and as $0$ when $a \ge a^R$. -/
noncomputable def EquilibriumPath.rationingUnemployment (P : E.EquilibriumPath m a) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun c => 1 - P.N c

/-- The frictional unemployment of an equilibrium path at recruiting cost $c$: unemployment
$1 - N(c)$ minus rationing unemployment, which is an unspecified real number when unemployment
has no limit as $c \to 0$.

Source: P. Michaillat, "Do Matching Frictions Explain Unemployment? Not in Bad Times", *American
Economic Review* 102(4) (2012), 1721–1750, read as posted on the author's site: Section III.A,
(16). -/
noncomputable def EquilibriumPath.frictionalUnemployment (P : E.EquilibriumPath m a) (c : ℝ) :
    ℝ :=
  (1 - P.N c) - P.rationingUnemployment

variable (E)

-- `f` is strictly increasing on `[0, ∞)`.
theorem strictMonoOn_f : StrictMonoOn E.f (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) E.contDiffOn_f.continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
  exact E.derivWithin_f_pos x (le_of_lt hx)

-- `f > 0` on `(0, ∞)`.
theorem f_pos {θ : ℝ} (hθ : 0 < θ) : 0 < E.f θ := by
  have := E.strictMonoOn_f (self_mem_Ici) (le_of_lt hθ) hθ
  rwa [E.f_zero] at this

-- `f < 1` on `[0, ∞)`.
theorem f_lt_one {θ : ℝ} (hθ : 0 ≤ θ) : E.f θ < 1 := by
  by_contra h
  rw [not_lt] at h
  have hθ1 : (0 : ℝ) ≤ θ + 1 := by linarith
  have h1 : 1 < E.f (θ + 1) := lt_of_le_of_lt h (E.strictMonoOn_f hθ hθ1 (by linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.mp (E.tendsto_f.eventually (gt_mem_nhds h1))
  have hT' := hT (max T (θ + 1)) (le_max_left _ _)
  have hmono := E.strictMonoOn_f.monotoneOn (show (0 : ℝ) ≤ θ + 1 by linarith)
    (show (0 : ℝ) ≤ max T (θ + 1) by
      have := le_max_right T (θ + 1)
      linarith) (le_max_right _ _)
  linarith

/-- **The recruiting-expense factor lies in $(0, 1)$.** In a matching environment with
job-destruction probability $s \in (0, 1)$ and discount factor $\delta \in (0, 1)$, the factor
$\kappa = 1 - \delta (1 - s)$ satisfies $0 < \kappa < 1$.

Source: derived here, for the factor $1 - (1 - s)\,\delta$ in condition (14) of P. Michaillat,
"Do Matching Frictions Explain Unemployment? Not in Bad Times", *American Economic Review*
102(4) (2012), 1721–1750, read as posted on the author's site: Section III.A. -/
theorem kappa_mem : E.kappa ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hs0, hs1⟩ := E.s_mem
  obtain ⟨hδ0, hδ1⟩ := E.δ_mem
  have h1 : 0 < E.δ * (1 - E.s) := mul_pos hδ0 (by linarith)
  have h2 : E.δ * (1 - E.s) < 1 := by nlinarith
  exact ⟨by unfold kappa; linarith, by unfold kappa; linarith⟩

-- The denominator of the Beveridge curve exceeds `1` for `θ > 0`.
private theorem one_lt_denom {θ : ℝ} (hθ : 0 < θ) : 1 < (1 - E.s) + E.s / E.f θ := by
  obtain ⟨hs0, _⟩ := E.s_mem
  have hf := E.f_pos hθ
  have hf1 := E.f_lt_one (le_of_lt hθ)
  have : E.s < E.s / E.f θ := by
    rw [lt_div_iff₀ hf]
    nlinarith
  linarith

-- The Beveridge curve lies in `(0, 1)` for `θ > 0`.
theorem beveridge_mem {θ : ℝ} (hθ : 0 < θ) : E.beveridge θ ∈ Ioo (0 : ℝ) 1 := by
  have h := E.one_lt_denom hθ
  exact ⟨by unfold beveridge; positivity, by
    unfold beveridge
    rw [div_lt_one (by linarith)]
    exact h⟩

-- The Beveridge curve is strictly increasing on `(0, ∞)`.
theorem strictMonoOn_beveridge : StrictMonoOn E.beveridge (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have hfx := E.f_pos hx'
  have hfxy : E.f x < E.f y := E.strictMonoOn_f (le_of_lt hx') (le_of_lt hy') hxy
  obtain ⟨hs0, _⟩ := E.s_mem
  have hdy := E.one_lt_denom hy'
  unfold beveridge
  refine one_div_lt_one_div_of_lt (by linarith) ?_
  have : E.s / E.f y < E.s / E.f x := div_lt_div_of_pos_left hs0 hfx hfxy
  linarith

-- The Beveridge curve is continuous on `(0, ∞)`.
theorem continuousOn_beveridge : ContinuousOn E.beveridge (Ioi 0) := by
  have hf : ContinuousOn E.f (Ioi 0) := E.contDiffOn_f.continuousOn.mono Ioi_subset_Ici_self
  unfold beveridge
  refine continuousOn_const.div (continuousOn_const.add (continuousOn_const.div hf
    fun x hx => (E.f_pos hx).ne')) fun x hx => (by
      have := E.one_lt_denom (show (0 : ℝ) < x from hx)
      linarith)

-- The Beveridge curve tends to `0` as `θ → 0` from above.
theorem tendsto_beveridge_zero : Tendsto E.beveridge (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hs0, hs1⟩ := E.s_mem
  have hf0 : Tendsto E.f (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc := (E.contDiffOn_f.continuousOn 0 self_mem_Ici).tendsto
      rw [E.f_zero] at hc
      exact hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    · filter_upwards [self_mem_nhdsWithin] with θ hθ using E.f_pos hθ
  have hinv : Tendsto (fun θ => (E.f θ)⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.comp hf0
  have hden : Tendsto (fun θ => (1 - E.s) + E.s / E.f θ) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_add_const_left _ _ ?_
    simp_rw [div_eq_mul_inv]
    exact hinv.const_mul_atTop hs0
  have := tendsto_inv_atTop_zero.comp hden
  refine this.congr fun θ => ?_
  simp [beveridge, Function.comp]

-- The Beveridge curve tends to `1` as `θ → ∞`.
theorem tendsto_beveridge_atTop : Tendsto E.beveridge atTop (𝓝 1) := by
  have h : Tendsto (fun θ => 1 / ((1 - E.s) + E.s / E.f θ)) atTop
      (𝓝 (1 / ((1 - E.s) + E.s / 1))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div E.tendsto_f
      one_ne_zero)) (by
        obtain ⟨hs0, hs1⟩ := E.s_mem
        rw [div_one]
        linarith)
  rw [div_one, sub_add_cancel, div_one] at h
  exact h

/-- **The Beveridge curve increases continuously from $0$ to $1$.** In a matching environment
with job-finding probability $f$ and job-destruction probability $s$, the Beveridge curve
$N(\theta) = 1/\bigl((1 - s) + s/f(\theta)\bigr)$ is strictly increasing and continuous on
$(0, \infty)$, tends to $0$ as $\theta \to 0^+$, and tends to $1$ as $\theta \to \infty$.

Here a matching environment has a job-finding probability $f$, continuously differentiable on
$[0, \infty)$ with $f' > 0$, $f(0) = 0$ and $f(\theta) \to 1$ as $\theta \to \infty$, a
vacancy-filling probability $q(\theta) = f(\theta)/\theta$, continuously differentiable,
positive and nonincreasing on $(0, \infty)$, a job-destruction probability $s \in (0, 1)$ and
a discount factor $\delta \in (0, 1)$.

Source: derived here, for the Beveridge curve (3) of P. Michaillat, "Do Matching Frictions Explain
Unemployment? Not in Bad Times", *American Economic Review* 102(4) (2012), 1721–1750, read as
posted on the author's site: Section I.A. -/
theorem beveridge_increases_from_zero_to_one :
    StrictMonoOn E.beveridge (Ioi 0) ∧ ContinuousOn E.beveridge (Ioi 0) ∧
      Tendsto E.beveridge (𝓝[>] 0) (𝓝 0) ∧ Tendsto E.beveridge atTop (𝓝 1) :=
  ⟨E.strictMonoOn_beveridge, E.continuousOn_beveridge, E.tendsto_beveridge_zero,
    E.tendsto_beveridge_atTop⟩

end Environment

-- The frictionless employment `N^R(a) = (α/w₀)^{1/(1-α)} a^{(1-γ)/(1-α)}` of the rationing model.
noncomputable def rationingEmployment (α w₀ γ a : ℝ) : ℝ :=
  (α / w₀) ^ (1 / (1 - α)) * a ^ ((1 - γ) / (1 - α))

-- The technology threshold `a^R = (w₀/α)^{1/(1-γ)}` of the rationing model.
noncomputable def rationingThreshold (α w₀ γ : ℝ) : ℝ := (w₀ / α) ^ (1 / (1 - γ))

namespace Environment

variable (E : Environment)

/-- **Rigid wages with diminishing returns ration jobs.** In the rationing model, with returns
$\alpha \in (0, 1)$ and rigid wage $w_0 a^\gamma$ ($w_0 > 0$, $\gamma \in [0, 1)$), let
$$a^R = \Bigl(\frac{w_0}{\alpha}\Bigr)^{1/(1 - \gamma)}, \qquad
N^R(a) = \Bigl(\frac{\alpha}{w_0}\Bigr)^{1/(1 - \alpha)} a^{(1 - \gamma)/(1 - \alpha)}.$$
For every technology $a \in (0, a^R)$:
1. $N^R(a) \in (0, 1)$ is the unique positive solution of $\alpha N^{\alpha - 1} =
   w_0 a^{\gamma - 1}$;
2. for every choice of equilibria $(\theta(c), N(c))$ of the rationing model at technology $a$,
   one for each recruiting cost $c > 0$, $N(c) \to N^R(a)$ as $c \to 0$, jobs are rationed, and
   rationing unemployment is $1 - N^R(a)$.

Here an equilibrium has tightness $\theta(c) > 0$, jobs are rationed when equilibrium employment
stays below some level $b < 1$ for every small enough $c > 0$, and rationing unemployment is the
limit of unemployment $1 - N(c)$ as $c \to 0$.

Source's version: the source states the result together with the case $a \ge a^R$, for the
equilibrium employment that its conditions define implicitly, and proves the case $a < a^R$ from
the continuity of the functions in its equilibrium condition.

Source: P. Michaillat, "Do Matching Frictions Explain Unemployment? Not in Bad Times", *American
Economic Review* 102(4) (2012), 1721–1750, read as posted on the author's site with its online
appendix: Section III.A, Proposition 4 with (14) and (15), and its proof in Online Appendix
A1. -/
theorem rationing_limit {α w₀ γ a : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hw₀ : 0 < w₀)
    (hγ : γ ∈ Ico (0 : ℝ) 1) (ha : 0 < a) (haR : a < rationingThreshold α w₀ γ) :
    (rationingEmployment α w₀ γ a ∈ Ioo (0 : ℝ) 1 ∧
      α * rationingEmployment α w₀ γ a ^ (α - 1) = w₀ * a ^ (γ - 1) ∧
      ∀ N : ℝ, 0 < N → α * N ^ (α - 1) = w₀ * a ^ (γ - 1) →
        N = rationingEmployment α w₀ γ a) ∧
    ∀ P : E.EquilibriumPath (.rationing α w₀ γ) a,
      Tendsto P.N (𝓝[>] 0) (𝓝 (rationingEmployment α w₀ γ a)) ∧ P.IsRationed ∧
        P.rationingUnemployment = 1 - rationingEmployment α w₀ γ a := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hγ0, hγ1⟩ := hγ
  set NR := rationingEmployment α w₀ γ a with hNR
  have h1α : 0 < 1 - α := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hαne : α - 1 ≠ 0 := by linarith
  -- positivity and the first-order condition at `N^R`
  have hNRpos : 0 < NR := by
    rw [hNR, rationingEmployment]
    have : 0 < α / w₀ := div_pos hα0 hw₀
    positivity
  have hNReq : α * NR ^ (α - 1) = w₀ * a ^ (γ - 1) := by
    rw [hNR, rationingEmployment, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (le_of_lt ha)]
    have e1 : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
    have e2 : (1 - γ) / (1 - α) * (α - 1) = γ - 1 := by field_simp; ring
    rw [e1, e2, Real.rpow_neg_one, inv_div]
    field_simp
  have hNRlt : NR < 1 := by
    have hx : NR = (α / w₀ * a ^ (1 - γ)) ^ (1 / (1 - α)) := by
      rw [hNR, rationingEmployment, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (le_of_lt ha)]
      congr 2
      ring
    rw [hx]
    refine Real.rpow_lt_one (by positivity) ?_ (by positivity)
    have hlt : a ^ (1 - γ) < w₀ / α := by
      have := Real.rpow_lt_rpow (le_of_lt ha) haR h1γ
      rwa [rationingThreshold, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel h1γ.ne', Real.rpow_one] at this
    rw [div_mul_eq_mul_div, div_lt_one hw₀]
    calc α * a ^ (1 - γ) < α * (w₀ / α) := mul_lt_mul_of_pos_left hlt hα0
      _ = w₀ := by field_simp
  -- `x ↦ x ^ (α - 1)` is strictly decreasing on `(0, ∞)`
  have hanti : ∀ x y : ℝ, 0 < x → x < y → y ^ (α - 1) < x ^ (α - 1) :=
    fun x y hx hxy => Real.rpow_lt_rpow_of_neg hx hxy (by linarith)
  refine ⟨⟨⟨hNRpos, hNRlt⟩, hNReq, fun N hN hNeq => ?_⟩, fun P => ?_⟩
  · have h : N ^ (α - 1) = NR ^ (α - 1) := by
      have := hNeq.trans hNReq.symm
      exact mul_left_cancel₀ hα0.ne' this
    calc N = (N ^ (α - 1)) ^ (α - 1)⁻¹ := (Real.rpow_rpow_inv (le_of_lt hN) hαne).symm
      _ = (NR ^ (α - 1)) ^ (α - 1)⁻¹ := by rw [h]
      _ = NR := Real.rpow_rpow_inv (le_of_lt hNRpos) hαne
  -- the equilibrium facts at each `c > 0`
  have hκ := E.kappa_mem
  have heq : ∀ c, 0 < c → 0 < P.N c ∧ P.N c < NR ∧ P.N c = E.beveridge (P.θ c) ∧
      α * P.N c ^ (α - 1) - w₀ * a ^ (γ - 1) = c * E.kappa / E.vacancyFilling (P.θ c) := by
    intro c hc
    obtain ⟨-, -, -, hθc, hN, hfoc⟩ := P.isEquilibrium c hc
    have hmem := E.beveridge_mem hθc
    have hq : 0 < E.vacancyFilling (P.θ c) := E.q_pos _ hθc
    have hpos : 0 < c * E.kappa / E.vacancyFilling (P.θ c) := by
      have := hκ.1
      positivity
    refine ⟨hN ▸ hmem.1, ?_, hN, hfoc⟩
    by_contra hge
    rw [not_lt] at hge
    have hle : P.N c ^ (α - 1) ≤ NR ^ (α - 1) := by
      rcases hge.lt_or_eq with hlt | heq'
      · exact le_of_lt (hanti _ _ hNRpos hlt)
      · rw [heq']
    have : α * P.N c ^ (α - 1) ≤ α * NR ^ (α - 1) := mul_le_mul_of_nonneg_left hle hα0.le
    linarith
  have htend : Tendsto P.N (𝓝[>] 0) (𝓝 NR) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set ε' := min ε (NR / 2) with hε'
    have hε'pos : 0 < ε' := lt_min hε (by linarith)
    set L := NR - ε' with hL
    have hLpos : 0 < L := by
      have := min_le_right ε (NR / 2)
      linarith
    have hLlt : L < NR := by linarith
    obtain ⟨Θ, hΘ⟩ := eventually_atTop.mp
      (E.tendsto_beveridge_atTop.eventually (lt_mem_nhds (show L < 1 by linarith)))
    set Θ' := max Θ 1 with hΘ'
    have hΘ'pos : 0 < Θ' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hbΘ : L < E.beveridge Θ' := hΘ Θ' (le_max_left _ _)
    have hqΘ : 0 < E.vacancyFilling Θ' := E.q_pos _ hΘ'pos
    set η := α * L ^ (α - 1) - w₀ * a ^ (γ - 1) with hη
    have hηpos : 0 < η := by
      have := hanti _ _ hLpos hLlt
      have : α * NR ^ (α - 1) < α * L ^ (α - 1) := mul_lt_mul_of_pos_left this hα0
      linarith
    refine ⟨η * E.vacancyFilling Θ' / E.kappa, by have := hκ.1; positivity, fun c hc hdist => ?_⟩
    have hc0 : 0 < c := hc
    obtain ⟨hNpos, hNlt, hNbev, hfoc⟩ := heq c hc0
    have hcδ : c < η * E.vacancyFilling Θ' / E.kappa := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc0] at hdist
      exact hdist
    have hNgt : L < P.N c := by
      by_contra hle
      rw [not_lt] at hle
      have hθlt : P.θ c < Θ' := by
        by_contra hge
        rw [not_lt] at hge
        have := E.strictMonoOn_beveridge.monotoneOn hΘ'pos (lt_of_lt_of_le hΘ'pos hge) hge
        rw [← hNbev] at this
        linarith
      have hqle : E.vacancyFilling Θ' ≤ E.vacancyFilling (P.θ c) :=
        E.antitoneOn_q (P.isEquilibrium c hc0).2.2.2.1 hΘ'pos (le_of_lt hθlt)
      have hpowle : L ^ (α - 1) ≤ P.N c ^ (α - 1) := by
        rcases hle.lt_or_eq with hlt | heq'
        · exact le_of_lt (hanti _ _ hNpos hlt)
        · rw [heq']
      have hlhs : η ≤ c * E.kappa / E.vacancyFilling (P.θ c) := by
        rw [← hfoc, hη]
        have := mul_le_mul_of_nonneg_left hpowle hα0.le
        linarith
      have hrhs : c * E.kappa / E.vacancyFilling (P.θ c) ≤ c * E.kappa / E.vacancyFilling Θ' :=
        div_le_div_of_nonneg_left (by have := hκ.1; positivity) hqΘ hqle
      have : c * E.kappa / E.vacancyFilling Θ' < η := by
        rw [div_lt_iff₀ hqΘ]
        have := hκ.1
        rw [lt_div_iff₀ this] at hcδ
        linarith
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor
    · have := min_le_left ε (NR / 2)
      linarith
    · linarith
  refine ⟨htend, ⟨(NR + 1) / 2, by linarith, ?_⟩, ?_⟩
  · filter_upwards [htend.eventually (gt_mem_nhds (show NR < (NR + 1) / 2 by linarith))] with c hc
    exact le_of_lt hc
  · exact (tendsto_const_nhds.sub htend).limUnder_eq

end Environment

end MathlibExt.Economics.JobRationing
