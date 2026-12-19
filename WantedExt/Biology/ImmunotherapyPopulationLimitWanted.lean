/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

namespace WantedExt.Biology.ImmunotherapyPopulationLimitWanted

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

inductive Species (G P Z W : Type*)
  | cancer : G → P → Species G P Z W
  | tcell : Z → Species G P Z W
  | cytokine : W → Species G P Z W
  deriving DecidableEq, Fintype

structure Parameters (G P Z W : Type*) [Fintype G] [Fintype P] where
  cancerBirth : P → ℝ≥0
  birthCompetition : P → P → ℝ≥0
  cancerDeath : P → ℝ≥0
  deathCompetition : P → P → ℝ≥0
  killing : Z → P → ℝ≥0
  switchRate : G → P → P → ℝ≥0
  inducedSwitch : G → W → P → P → ℝ≥0
  mutationProb : G → ℝ≥0
  mutationProb_le_one : ∀ g, mutationProb g ≤ 1
  offspring : (G × P) → (G × P) → ℝ≥0
  offspring_sum : ∀ a, ∑ b, offspring a b = 1
  offspring_diag : ∀ a, offspring a a = 0
  tcellBirth : Z → ℝ≥0
  tcellDeath : Z → ℝ≥0
  stimulation : Z → P → ℝ≥0
  cytokineDeath : W → ℝ≥0
  killRelease : W → Z → P → ℕ
  stimulationRelease : W → Z → P → ℕ

inductive Event (G P Z W : Type*)
  | clonalBirth : G → P → Event G P Z W
  | mutantBirth : (G × P) → (G × P) → Event G P Z W
  | cancerDeath : G → P → Event G P Z W
  | switch : G → P → P → Event G P Z W
  | kill : G → P → Z → Event G P Z W
  | tcellBirth : Z → Event G P Z W
  | tcellDeath : Z → Event G P Z W
  | stimulation : G → P → Z → Event G P Z W
  | cytokineDeath : W → Event G P Z W
  deriving DecidableEq, Fintype

noncomputable def netBirth {G P Z W : Type*} [Fintype G] [Fintype P]
    (a : Parameters G P Z W) (x : Species G P Z W → ℝ) (p : P) : ℝ :=
  a.cancerBirth p - ∑ q : G × P, a.birthCompetition p q.2 * x (.cancer q.1 q.2)

noncomputable def switching {G P Z W : Type*} [Fintype G] [Fintype P] [Fintype W]
    (a : Parameters G P Z W) (x : Species G P Z W → ℝ) (g : G) (p q : P) : ℝ :=
  a.switchRate g p q + ∑ w, a.inducedSwitch g w p q * x (.cytokine w)

noncomputable def rate {G P Z W : Type*} [Fintype G] [Fintype P] [Fintype W]
    (a : Parameters G P Z W) (x : Species G P Z W → ℝ) : Event G P Z W → ℝ
  | .clonalBirth g p => x (.cancer g p) * (1 - a.mutationProb g) * max (netBirth a x p) 0
  | .mutantBirth q r =>
      x (.cancer q.1 q.2) * a.mutationProb q.1 * a.offspring q r * max (netBirth a x q.2) 0
  | .cancerDeath g p => x (.cancer g p) *
      (a.cancerDeath p + (∑ q : G × P, a.deathCompetition p q.2 * x (.cancer q.1 q.2)) +
        max (-netBirth a x p) 0)
  | .switch g p q => x (.cancer g p) * switching a x g p q
  | .kill g p z => x (.cancer g p) * a.killing z p * x (.tcell z)
  | .tcellBirth z => x (.tcell z) * a.tcellBirth z
  | .tcellDeath z => x (.tcell z) * a.tcellDeath z
  | .stimulation g p z => x (.tcell z) * a.stimulation z p * x (.cancer g p)
  | .cytokineDeath w => x (.cytokine w) * a.cytokineDeath w

noncomputable def jump {G P Z W : Type*} [Fintype G] [Fintype P]
    [DecidableEq G] [DecidableEq P] [DecidableEq Z] [DecidableEq W]
    (a : Parameters G P Z W) : Event G P Z W → Species G P Z W → ℝ
  | .clonalBirth g p => Pi.single (.cancer g p) 1
  | .mutantBirth _ r => Pi.single (.cancer r.1 r.2) 1
  | .cancerDeath g p => -Pi.single (.cancer g p) 1
  | .switch g p q =>
      Pi.single (.cancer g q) 1 -
        Pi.single (.cancer g p) 1
  | .kill g p z => fun i =>
      -(Pi.single (.cancer g p) 1 : Species G P Z W → ℝ) i +
        (match i with
        | .cytokine w => (a.killRelease w z p : ℝ)
        | _ => 0)
  | .tcellBirth z => Pi.single (.tcell z) 1
  | .tcellDeath z => -Pi.single (.tcell z) 1
  | .stimulation _ p z => fun i =>
      (Pi.single (.tcell z) 1 : Species G P Z W → ℝ) i +
        (match i with
        | .cytokine w => (a.stimulationRelease w z p : ℝ)
        | _ => 0)
  | .cytokineDeath w => -Pi.single (.cytokine w) 1

noncomputable def drift {G P Z W : Type*}
    [Fintype G] [Fintype P] [Fintype Z] [Fintype W]
    [DecidableEq G] [DecidableEq P] [DecidableEq Z] [DecidableEq W]
    (a : Parameters G P Z W) (x : Species G P Z W → ℝ) (i : Species G P Z W) : ℝ :=
  ∑ e, rate a x e * jump a e i

noncomputable def rescaled {G P Z W : Type*} (K : ℕ)
    (n : Species G P Z W → ℕ) : Species G P Z W → ℝ :=
  fun i => (n i : ℝ) / K

structure IsPopulationPath {G P Z W : Type*}
    [Fintype G] [Fintype P] [Fintype Z] [Fintype W]
    [DecidableEq G] [DecidableEq P] [DecidableEq Z] [DecidableEq W]
    (a : Parameters G P Z W) (K : ℕ) (Y : Event G P Z W → ℝ≥0 → ℕ)
    (X : ℝ → Species G P Z W → ℕ) : Prop where
  measurable_coord : ∀ i, Measurable fun t => X t i
  rightContinuous_coord : ∀ i t, 0 ≤ t →
    ContinuousWithinAt (fun s => X s i) (Ici t) t
  integrable_rate : ∀ e T, 0 ≤ T →
    IntervalIntegrable (fun s => (K : ℝ) * rate a (rescaled K (X s)) e) volume 0 T
  timeChange : ∀ t, 0 ≤ t → ∀ i,
    (X t i : ℝ) = X 0 i + ∑ e,
      (Y e (Real.toNNReal (∫ s in (0 : ℝ)..t,
        (K : ℝ) * rate a (rescaled K (X s)) e)) : ℝ) * jump a e i

def IsSolution {G P Z W : Type*}
    [Fintype G] [Fintype P] [Fintype Z] [Fintype W]
    [DecidableEq G] [DecidableEq P] [DecidableEq Z] [DecidableEq W]
    (a : Parameters G P Z W) (v₀ : Species G P Z W → ℝ)
    (n : ℝ → Species G P Z W → ℝ) : Prop :=
  n 0 = v₀ ∧ (∀ t, 0 ≤ t → ∀ i, 0 ≤ n t i) ∧
    ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun s => n s i) (drift a (n t) i) (Ici 0) t

/-- **Large-population limit of the individual-based immunotherapy model.**
For finite type spaces, nonnegative model coefficients, normalized mutation laws with
no self-mutation and fixed natural-number cytokine releases, almost-sure convergence of
initial counts divided by capacity to a deterministic nonnegative state implies almost-sure
uniform convergence on every compact nonnegative time interval to the unique global
nonnegative solution of the mean-drift system with that initial state.

`Species G P Z W` is the tagged disjoint union `(G × P) ⊔ Z ⊔ W`: `cancer g p`
is a cancer cell of genotype `g` and phenotype `p`, `tcell z` is a T cell of type `z`,
and `cytokine w` is a cytokine of type `w`.

The fields of `Parameters` correspond to the source symbols as follows:
`cancerBirth p = b(p)`, `birthCompetition p q = c_b(p,q)`,
`cancerDeath p = d(p)`, `deathCompetition p q = c(p,q)`,
`killing z p = t(z,p)`, `switchRate g p q = s^g(p,q)`,
`inducedSwitch g w p q = s^g_w(p,q)`, `mutationProb g = μ_g`,
`offspring a b = m(a,b)`, `tcellBirth z = b(z)`, `tcellDeath z = d(z)`,
`stimulation z p = b(z,p)`, `cytokineDeath w = d(w)`,
`killRelease w z p = ℓ^kill_w(z,p)` and
`stimulationRelease w z p = ℓ^prod_w(z,p)`.
All coefficients and offspring probabilities are nonnegative, represented in `ℝ≥0`.
`mutationProb_le_one` requires `μ_g ≤ 1`; `offspring_sum` requires
`∑ b, m(a,b) = 1`; `offspring_diag` requires `m(a,a) = 0`, so mutant offspring
never have their parent's type. Both release fields take values in `ℕ`.

For a rescaled state `x`, write `x_(g,p) = x (cancer g p)`, `x_z = x (tcell z)`
and `x_w = x (cytokine w)`. The competition-reduced reproduction is
`B_p(x) = netBirth a x p = b(p) - ∑ (g̃,p̃), c_b(p,p̃) * x_(g̃,p̃)`;
`B_p⁺ = max B_p 0` generates births and `B_p⁻ = max (-B_p) 0` extra deaths.
The switching rate is
`S^g_pq(x) = switching a x g p q = s^g(p,q) + ∑ w, s^g_w(p,q) * x_w`.

`Event` has nine channels. Their macroscopic rates `rate a x e` and unscaled count
changes `jump a e` are the following, where `δ_i` is the unit vector of species `i`:
* `clonalBirth g p`: rate `x_(g,p) * (1 - μ_g) * B_p⁺`; jump `δ_(g,p)`.
* `mutantBirth (g,p) (h,q)`: rate `x_(g,p) * μ_g * m((g,p),(h,q)) * B_p⁺`;
  jump `δ_(h,q)`.
* `cancerDeath g p`: rate
  `x_(g,p) * (d(p) + ∑ (h,q), c(p,q) * x_(h,q) + B_p⁻)`;
  jump `-δ_(g,p)`.
* `switch g p q`: rate `x_(g,p) * S^g_pq(x)`;
  jump `δ_(g,q) - δ_(g,p)`, preserving genotype.
* `kill g p z`: rate `x_(g,p) * t(z,p) * x_z`;
  jump `-δ_(g,p) + ∑ w, ℓ^kill_w(z,p) * δ_w`.
* `tcellBirth z`: rate `x_z * b(z)`; jump `δ_z`.
* `tcellDeath z`: rate `x_z * d(z)`; jump `-δ_z`.
* `stimulation g p z`: rate `x_z * b(z,p) * x_(g,p)`;
  jump `δ_z + ∑ w, ℓ^prod_w(z,p) * δ_w`.
* `cytokineDeath w`: rate `x_w * d(w)`; jump `-δ_w`.
At natural-number counts `N` and capacity `K > 0`, `rescaled K N = N / K`
coordinatewise and the event rate is `K * rate a (rescaled K N) e`.
At capacity zero the rescaling is totalized by real division by zero.

`IsPopulationPath a K Y X` requires measurable natural-number coordinate paths,
right continuity at every `t ≥ 0`, and interval integrability of
`s ↦ K * rate a (rescaled K (X s)) e` on `[0,T]` for each event and `T ≥ 0`.
For every species and `t ≥ 0` it requires the random time-change identity
`X(t) = X(0) + ∑ e, Y_e(∫₀ᵗ K * rate a (X(s) / K) e ds) * jump a e`.
Clock arguments are represented using `Real.toNNReal`. Counts are finite at all times
and integrated rates are finite on compact intervals.

The mean drift is `drift a x i = ∑ e, rate a x e * jump a e i`.
`IsSolution a v₀ n` means `n(0) = v₀`, `n_i(t) ≥ 0` for all `t ≥ 0`, and
`d n_i(t) / dt = drift a (n(t)) i` on `[0,∞)`, using the right derivative at zero.
In particular the T-cell and cytokine equations are
`n'_z = n_z * (b(z) - d(z) + ∑ (g,p), b(z,p) * n_(g,p))` and
`n'_w = -d(w) * n_w + ∑ (g,p), n_(g,p) * ∑ z,
  (ℓ^kill_w(z,p) * t(z,p) + ℓ^prod_w(z,p) * b(z,p)) * n_z`.
The cancer balance is the sum of the birth, death, switching and killing channels above;
in particular, its mutational influx retains `B_p⁺`. These positive parts make the full
drift piecewise polynomial.

All capacities are realized on one probability space. Each driving clock is a unit-rate
Poisson process: it starts at zero almost surely, has monotone right-continuous paths,
independent increments, and Poisson increments of mean `t - s` for `s ≤ t`.
Event clocks are independent within each capacity, and the initial state is independent
of its driving clocks. Independence across capacities is not required. Counts at each
fixed time are measurable, and the population-path conditions hold almost surely for
positive capacities. Uniqueness concerns nonnegative times. The convergence conclusion
uses the finite-dimensional sup norm and an extended nonnegative supremum, so it has
no boundedness convention for real suprema; for each `T > 0` the limit is zero almost surely.

Source: M. Baar, L. Coquille, H. Mayer, M. Hölzel, M. Rogava, T. Tüting and A. Bovier,
"A stochastic model for immunotherapy of cancer", Scientific Reports 6 (2016), 24169,
https://doi.org/10.1038/srep24169; arXiv:1505.00452, model definition and Proposition 1,
https://doi.org/10.48550/arXiv.1505.00452. -/
theorem_wanted immunotherapy_population_limit {G P Z W Ω : Type*}
    [Fintype G] [Fintype P] [Fintype Z] [Fintype W]
    [DecidableEq G] [DecidableEq P] [DecidableEq Z] [DecidableEq W]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Parameters G P Z W)
    (Y : ℕ → Event G P Z W → ℝ≥0 → Ω → ℕ)
    (X : ℕ → Ω → ℝ → Species G P Z W → ℕ)
    (v₀ : Species G P Z W → ℝ) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hpoisson : ∀ K e,
      (∀ᵐ ω ∂μ, Y K e 0 ω = 0 ∧ Monotone (fun t => Y K e t ω) ∧
        ∀ t, ContinuousWithinAt (fun s => Y K e s ω) (Ici t) t) ∧
      HasIndepIncrements (Y K e) μ ∧
      ∀ s t : ℝ≥0, s ≤ t →
        HasLaw (fun ω => Y K e t ω - Y K e s ω) (poissonMeasure (t - s)) μ)
    (hindep : ∀ K, iIndepFun (fun e ω => fun t => Y K e t ω) μ)
    (hinit_indep : ∀ K, IndepFun (fun ω => X K ω 0)
      (fun ω => fun e t => Y K e t ω) μ)
    (hmeasurable : ∀ K t, Measurable (fun ω => X K ω t))
    (hmodel : ∀ K, 0 < K → ∀ᵐ ω ∂μ,
      IsPopulationPath a K (fun e t => Y K e t ω) (X K ω))
    (hinitial : ∀ᵐ ω ∂μ,
      Tendsto (fun K => rescaled K (X K ω 0)) atTop (𝓝 v₀)) :
    ∃ n : ℝ → Species G P Z W → ℝ,
      IsSolution a v₀ n ∧
      (∀ n' : ℝ → Species G P Z W → ℝ, IsSolution a v₀ n' →
        ∀ t, 0 ≤ t → n' t = n t) ∧
      ∀ T : ℝ, 0 < T → ∀ᵐ ω ∂μ,
        Tendsto (fun K => ⨆ t ∈ Icc 0 T,
          ENNReal.ofReal ‖rescaled K (X K ω t) - n t‖) atTop (𝓝 0)

end WantedExt.Biology.ImmunotherapyPopulationLimitWanted
