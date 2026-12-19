/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# A dividing cell population with parasite loads and reinfection

Cells carry a quantity of parasites in `[0, ∞]`. Between events the load of a cell follows a jump
diffusion with drift `g`, diffusion `√(2 σ²)` and compensated jumps of intensity `p`; the loads
`0` and `∞` are absorbing for this dynamics. A cell divides at the constant rate `b` into two cells
with the loads `Θ x` and `(1 - Θ) x`, dies at the constant rate `d`, is reinfected from a reservoir
at the rate `λ x` by a random amount, and is reinfected by the parasites released at cell lysis
at the rate `r (m̄ t)`, where `m̄ t = e^{-(b-d) t} E ⟨Z_t, Id⟩` is the mean quantity of
parasites per expected cell.

This module formalises the model through the laws of its pieces: the dynamics of the load of a
cell between divisions is described by its martingale problem (`IsMartingaleProcess`), a
stochastic flow of such dynamics is `IsFlow`, and the population is the tree of cells built by
Ulam–Harris labels from independent drivers (`Drivers`, `IsPopulation`). The lineage of a living
cell is the path of its ancestors (`Population.lineage`), and the *typical cell* is the process
that solves the martingale problem of `Model.lineageGenerator` (`IsLineageProcess`).

## Main definitions

* `Model`, `Model.Assumptions`: the coefficients and Assumption EU of the source.
* `freeGenerator`, `lineageGenerator`: the generators of the load of a cell between divisions and
  of the typical cell.
* `IsMartingaleProcess`, `IsFlow`: the martingale problem for a càdlàg process and a flow of
  solutions.
* `Drivers`, `Population.birth`, `Population.alive`, `Population.load`, `Population.lineage`,
  `Population.empirical`, `IsPopulation`: the tree of cells and the population of the source.
* `Model.lineageL`: the generator of the typical cell, whose martingale problem is the one that
  the typical cell solves.

## Modelling choices

* The stochastic differential equations of the source are formalised through their martingale
  problems (weak formulation): the compensated Poisson integral with respect to a measure of
  infinite activity is not available, and by Itô's formula a strong solution solves the
  martingale problem. Existence of a solution of the martingale problem therefore follows from the
  source's strong existence. For a given mean function `m` the equation of a cell is a classical
  jump SDE with time-dependent coefficients; its martingale problem solutions are weak solutions
  (T. G. Kurtz, *Equivalence of stochastic equations and martingale problems*, in Stochastic
  Analysis 2010, Springer, 2011, pp. 113–130) and are unique in law by the Yamada–Watanabe theorem
  for jump SDEs (M. Barczy, Z. Li and G. Pap, *Yamada–Watanabe results for stochastic differential
  equations with jumps*, ALEA 12 (2015), 129–161), applied to the problem stopped at the exit time
  of `[0, n]` with `n → ∞`. Strong (pathwise) uniqueness itself is not expressed, and neither is
  the uniqueness of the mean function `m`, which is a fixed point of the mean-field closure and is
  unique only under additional assumptions on `r`.
* The mean quantity of parasites per expected cell can be `+∞` under Assumption EU (for example
  `b = d = 0`, `σ = p = λ = r = 0`, `g x = x²` and `x₀ = 1`: the load explodes at time `1`), so it
  is a value in `[0, ∞]` and the lysis reinfection rate is `r` extended by `r ∞ = sup r` (`r` is
  bounded and nondecreasing); this is the reading of the source.

## References

* C. Smadi, *Parasite infection in a cell population with deaths and reinfections*, MathematicS in
  Action 12 (2023), 23–47, <https://doi.org/10.5802/msia.30>; preprint arXiv:2111.05084v1,
  whose numbering is used: Section 1, Assumption EU and Propositions 1.1 and 1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Domains.Biology.Ecology.ParasiteLoadPopulation

/-- An Ulam–Harris label: the path from the founder to a cell, the most recent choice first
(`false` for the first daughter `Θ x`, `true` for the second daughter `(1 - Θ) x`).

Source: Smadi (2023), Section 1.4. -/
abbrev Cell := List Bool

/-- A **path** of loads in `[0, ∞]`, indexed by time. -/
abbrev Path := ℝ≥0 → ℝ≥0∞

/-- The coefficients of the model: the division rate `b`, the death rate `d`, the law `κ` of the
division fraction `Θ`, the measure `jump` of the compensated jumps of the load, the laws
`reservoir` and `lysis` of the amounts of the two kinds of reinfection, and the functions `g`
(drift), `σ` (diffusion), `p` (jump intensity), `lam` (reservoir reinfection rate) and `r`
(lysis reinfection rate) on loads in `[0, ∞)`.

Source: Smadi (2023), Section 1. -/
structure Model where
  /-- The division rate. -/
  b : ℝ≥0
  /-- The death rate. -/
  d : ℝ≥0
  /-- The law of the fraction `Θ ∈ (0, 1)` of the load that the first daughter receives. -/
  κ : Measure ℝ
  /-- The jump measure `π` of the load. -/
  jump : Measure ℝ
  /-- The law `𝔍` of the amount of a reinfection from the reservoir. -/
  reservoir : Measure ℝ
  /-- The law `𝔓` of the amount of a reinfection by parasites released at cell lysis. -/
  lysis : Measure ℝ
  /-- The drift. -/
  g : ℝ → ℝ
  /-- The diffusion coefficient, the noise being `√(2 σ²) dB`. -/
  σ : ℝ → ℝ
  /-- The intensity of the compensated jumps. -/
  p : ℝ → ℝ
  /-- The rate of reinfection from the reservoir. -/
  lam : ℝ → ℝ
  /-- The rate of reinfection by the parasites released at cell lysis, as a function of the mean
  quantity of parasites per expected cell. -/
  r : ℝ → ℝ

/-- The modulus `φ x = x (1 - ln x)` for `x ≤ 1` and `φ x = 1` for `x > 1` of the drift.

Source: Smadi (2023), Assumption EU i). -/
noncomputable def modulus (x : ℝ) : ℝ :=
  if x ≤ 1 then x * (1 - Real.log x) else 1

/-- **Assumption EU** and the assumptions on the laws: `p` is locally Lipschitz, nondecreasing with
`p 0 = 0`; `g` is continuous with `g 0 = 0` and the modulus `φ` of continuity on `[0, n]`; `σ` is
`1/2`-Hölder on compacts with `σ 0 = 0`; `∫ (z ∧ z²) π(dz) < ∞`; `r` and `lam` are continuous, `r`
is nondecreasing and bounded with `r 0 = 0`, `lam` is nonnegative; the laws `𝔍` and `𝔓` are
probability measures on `[0, ∞)` with finite means; `κ` is a symmetric probability measure on
`(0, 1)` with `E ln (1 / Θ) < ∞`.

Source: Smadi (2023), Assumption EU and Section 1.3. -/
structure Model.Assumptions (M : Model) : Prop where
  /-- `p` is locally Lipschitz on `[0, ∞)`. -/
  p_lipschitz : ∀ R : ℝ, ∃ L : ℝ, ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |M.p x - M.p y| ≤ L * |x - y|
  /-- `p` is nondecreasing on `[0, ∞)`. -/
  p_mono : MonotoneOn M.p (Ici 0)
  /-- `p 0 = 0`. -/
  p_zero : M.p 0 = 0
  /-- `g` is continuous on `[0, ∞)`. -/
  g_cont : ContinuousOn M.g (Ici 0)
  /-- `g 0 = 0`. -/
  g_zero : M.g 0 = 0
  /-- The modulus of continuity of `g` on `[0, n]`. -/
  g_modulus : ∀ n : ℕ, ∃ B : ℝ, ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ n →
    |M.g y - M.g x| ≤ B * modulus (y - x)
  /-- `σ` is Hölder continuous with index `1/2` on compacts. -/
  σ_holder : ∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
    |M.σ x - M.σ y| ≤ C * Real.sqrt |x - y|
  /-- `σ 0 = 0`. -/
  σ_zero : M.σ 0 = 0
  /-- The jump measure lives on `[0, ∞)`. -/
  jump_support : M.jump (Iio 0) = 0
  /-- `∫ (z ∧ z²) π(dz) < ∞`. -/
  jump_integrable : ∫⁻ z, ENNReal.ofReal (min z (z ^ 2)) ∂M.jump < ∞
  /-- `r` is continuous on `[0, ∞)`. -/
  r_cont : ContinuousOn M.r (Ici 0)
  /-- `r` is nondecreasing on `[0, ∞)`. -/
  r_mono : MonotoneOn M.r (Ici 0)
  /-- `r` is bounded on `[0, ∞)`. -/
  r_bdd : BddAbove (M.r '' Ici 0)
  /-- `r 0 = 0`. -/
  r_zero : M.r 0 = 0
  /-- `lam` is continuous on `[0, ∞)`. -/
  lam_cont : ContinuousOn M.lam (Ici 0)
  /-- `lam` is nonnegative on `[0, ∞)`. -/
  lam_nonneg : ∀ x, 0 ≤ x → 0 ≤ M.lam x
  /-- `𝔍` is a probability measure on `[0, ∞)`. -/
  reservoir_prob : IsProbabilityMeasure M.reservoir ∧ M.reservoir (Iio 0) = 0
  /-- `𝔍` has a finite mean. -/
  reservoir_mean : ∫⁻ i, ENNReal.ofReal i ∂M.reservoir < ∞
  /-- `𝔓` is a probability measure on `[0, ∞)`. -/
  lysis_prob : IsProbabilityMeasure M.lysis ∧ M.lysis (Iio 0) = 0
  /-- `𝔓` has a finite mean. -/
  lysis_mean : ∫⁻ q, ENNReal.ofReal q ∂M.lysis < ∞
  /-- `κ` is a probability measure on `(0, 1)`. -/
  κ_prob : IsProbabilityMeasure M.κ ∧ M.κ (Ioo 0 1)ᶜ = 0
  /-- `κ` is symmetric: `Θ` and `1 - Θ` have the same law. -/
  κ_symm : M.κ.map (fun θ => 1 - θ) = M.κ
  /-- `E ln (1 / Θ) < ∞`. -/
  κ_log : ∫⁻ θ, ENNReal.ofReal (-Real.log θ) ∂M.κ < ∞

/-- A **test function**: twice continuously differentiable with compact support. -/
def IsTestFunction (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ HasCompactSupport f

/-- The value `f x` of a test function at a load `x ∈ [0, ∞]`, with `f ∞ = 0`. -/
noncomputable def evalAt (f : ℝ → ℝ) (x : ℝ≥0∞) : ℝ :=
  if x = ⊤ then 0 else f x.toReal

namespace Model

variable (M : Model)

/-- The **generator of the load of a cell between divisions** when the lysis reinfection rate is
`rate`: at a finite load `x`,
`g(x) f'(x) + σ²(x) f''(x) + p(x) ∫ (f(x+z) - f(x) - z f'(x)) π(dz) +
λ(x) ∫ (f(x+i) - f(x)) 𝔍(di) + rate ∫ (f(x+q) - f(x)) 𝔓(dq)`, and `0` at the absorbing load `∞`.

Source: Smadi (2023), Section 1.1 (the generator `𝒢`) and Section 1.2. -/
noncomputable def freeGenerator (rate : ℝ) (f : ℝ → ℝ) (x : ℝ≥0∞) : ℝ :=
  if x = ⊤ then 0 else
    M.g x.toReal * deriv f x.toReal + M.σ x.toReal ^ 2 * deriv (deriv f) x.toReal +
    M.p x.toReal * ∫ z, (f (x.toReal + z) - f x.toReal - z * deriv f x.toReal) ∂M.jump +
    M.lam x.toReal * ∫ i, (f (x.toReal + i) - f x.toReal) ∂M.reservoir +
    rate * ∫ q, (f (x.toReal + q) - f x.toReal) ∂M.lysis

/-- The **generator of the typical cell**: `freeGenerator` plus the divisions at the size-biased
rate `2 b`, `2 b ∫ (f(θ x) - f(x)) κ(dθ)`; the death rate does not enter.

Source: Smadi (2023), Proposition 1.2, Eq. (1.5). -/
noncomputable def lineageGenerator (rate : ℝ) (f : ℝ → ℝ) (x : ℝ≥0∞) : ℝ :=
  M.freeGenerator rate f x +
    (if x = ⊤ then 0 else 2 * (M.b : ℝ) * ∫ θ, (f (θ * x.toReal) - f x.toReal) ∂M.κ)

/-- The lysis reinfection rate at the mean quantity of parasites `m ∈ [0, ∞]` per expected cell:
`r m` for `m < ∞` and `sup r` for `m = ∞` (`r` is bounded and nondecreasing).

Source: Smadi (2023), Assumption EU iv) and Section 1.2 (the value at `∞` is the reading adopted
here). -/
noncomputable def rExt (m : ℝ≥0∞) : ℝ :=
  if m = ⊤ then sSup (M.r '' Ici 0) else M.r m.toReal

end Model

/-- The σ-algebra of the process `Y` up to time `s`: generated by `Y r`, `r ≤ s`. -/
abbrev pastSigma {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ≥0∞) (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ r : Iic s, MeasurableSpace.comap (Y r) inferInstance

/-- The **Dynkin process** of `f` along the path `y` for the time-dependent generator `L` started
at `x₀`: `f(y u) - f(x₀) - ∫₀ᵘ L s f (y s) ds`. -/
noncomputable def dynkin (L : ℝ≥0 → (ℝ → ℝ) → ℝ≥0∞ → ℝ) (f : ℝ → ℝ) (x₀ : ℝ≥0∞) (u : ℝ≥0)
    (y : Path) : ℝ :=
  evalAt f (y u) - evalAt f x₀ - ∫ s in Ioc (0 : ℝ) u, L s.toNNReal f (y s.toNNReal)

/-- A process `Y` on a probability space `(Ω, P)` **solves the martingale problem** for the
time-dependent generator `L` started at `x₀`: every path is càdlàg, `Y` starts at `x₀` almost
surely, and for every test function `f` the Dynkin process of `f` is integrable and a martingale
for the natural filtration of `Y`.

Source: Smadi (2023), Proposition 1.1 (the martingale `M^f`), in the weak formulation. -/
structure IsMartingaleProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (L : ℝ≥0 → (ℝ → ℝ) → ℝ≥0∞ → ℝ) (x₀ : ℝ≥0∞) (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ≥0∞) :
    Prop where
  /-- `P` is a probability measure. -/
  prob : IsProbabilityMeasure P
  /-- The coordinates of the process are measurable. -/
  measurable : ∀ t, Measurable (Y t)
  /-- Every path is càdlàg. -/
  cadlag : ∀ ω, IsCadlag fun t => Y t ω
  /-- The process starts at `x₀`. -/
  start : ∀ᵐ ω ∂P, Y 0 ω = x₀
  /-- The Dynkin processes are integrable. -/
  integrable : ∀ f, IsTestFunction f → ∀ u : ℝ≥0,
    Integrable (fun ω => dynkin L f x₀ u fun t => Y t ω) P
  /-- The Dynkin processes are martingales. -/
  martingale : ∀ f, IsTestFunction f → ∀ s u : ℝ≥0, s ≤ u → ∀ A : Set Ω,
    MeasurableSet[pastSigma Y s] A →
      ∫ ω in A, dynkin L f x₀ u (fun t => Y t ω) ∂P = ∫ ω in A, dynkin L f x₀ s (fun t => Y t ω) ∂P

namespace Model

variable (M : Model)

/-- The generator of the load of a cell born at the time `t₀` between divisions, when the mean
quantity of parasites per expected cell is `m`. -/
noncomputable def freeL (m : ℝ≥0 → ℝ≥0∞) (t₀ : ℝ≥0) (s : ℝ≥0) (f : ℝ → ℝ) (x : ℝ≥0∞) : ℝ :=
  M.freeGenerator (M.rExt (m (t₀ + s))) f x

/-- The generator of the typical cell when the mean quantity of parasites per expected cell is
`m`. -/
noncomputable def lineageL (m : ℝ≥0 → ℝ≥0∞) (s : ℝ≥0) (f : ℝ → ℝ) (x : ℝ≥0∞) : ℝ :=
  M.lineageGenerator (M.rExt (m s)) f x

end Model

variable (M : Model) {E : Type*} [MeasurableSpace E]

/-- A **stochastic flow** of the load dynamics: a map `Φ x t₀ ξ` of the initial load, the birth
time and a noise `ξ` of law `ν`, jointly measurable at every time with càdlàg paths, such that
for every initial load and birth time the process `ξ ↦ Φ x t₀ ξ` on `(E, ν)` solves the martingale
problem of `freeL` started at `x`.

Source: Smadi (2023), Section 1.1 and Section 1.4 (the flows `Φ^u`). -/
structure IsFlow (m : ℝ≥0 → ℝ≥0∞) (ν : Measure E) (Φ : ℝ≥0∞ → ℝ≥0 → E → Path) : Prop where
  /-- The flow is jointly measurable at every time. -/
  measurable : ∀ t, Measurable fun q : ℝ≥0∞ × ℝ≥0 × E => Φ q.1 q.2.1 q.2.2 t
  /-- The process of the flow solves the martingale problem. -/
  law : ∀ (x : ℝ≥0∞) (t₀ : ℝ≥0), IsMartingaleProcess (M.freeL m t₀) x ν fun t ξ => Φ x t₀ ξ t

/-- The **drivers** of the cells: for each cell `a`, a noise for the flow of its load, a unit
exponential clock for its lifetime, a mark for the division fraction and a coin for the choice
between division and death. -/
structure Drivers (E Ω : Type*) where
  /-- The noise of the flow of the load of the cell. -/
  noise : Cell → Ω → E
  /-- The clock: the lifetime of the cell is `clock / (b + d)`. -/
  clock : Cell → Ω → ℝ
  /-- The division fraction `Θ`. -/
  mark : Cell → Ω → ℝ
  /-- The coin: the cell divides if `coin * (b + d) < b` and dies otherwise. -/
  coin : Cell → Ω → ℝ

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (x₀ : ℝ≥0∞) (D : Drivers E Ω)
  (Φ : ℝ≥0∞ → ℝ≥0 → E → Path)

namespace Population

/-- The lifetime of a cell: `clock / (b + d)`, infinite if `b + d = 0`. -/
noncomputable def lifetime (a : Cell) (ω : Ω) : ℝ≥0∞ :=
  if M.b + M.d = 0 then ⊤ else ENNReal.ofReal (D.clock a ω / ((M.b : ℝ) + M.d))

/-- The cell `a` divides at the end of its life (and does not die). -/
noncomputable def divides (a : Cell) (ω : Ω) : Bool :=
  decide (D.coin a ω * ((M.b : ℝ) + M.d) < M.b)

/-- The load fraction of a daughter: `Θ` for the first daughter (`false`) and `1 - Θ` for the
second. -/
noncomputable def fraction (c : Bool) (θ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if c then 1 - θ else θ)

/-- The **birth time and initial load** of a cell: the founder (label `[]`) is born at time `0`
with the load `x₀`; a daughter of a dividing cell `a` that was born is born when `a` divides, with
the load `Θ` or `1 - Θ` times the load of `a` at that time; the other cells are never born
(birth time `∞`, load `0`). -/
noncomputable def data : Cell → Ω → ℝ≥0∞ × ℝ≥0∞
  | [], _ => (0, x₀)
  | c :: a, ω =>
    if (data a ω).1 ≠ ⊤ ∧ lifetime M D a ω ≠ ⊤ ∧ divides M D a ω = true then
      ((data a ω).1 + lifetime M D a ω,
        fraction c (D.mark a ω) *
          Φ (data a ω).2 (data a ω).1.toNNReal (D.noise a ω) (lifetime M D a ω).toNNReal)
    else (⊤, 0)

/-- The birth time of a cell. -/
noncomputable def birth (a : Cell) (ω : Ω) : ℝ≥0∞ :=
  (data M x₀ D Φ a ω).1

/-- The path of the load of a cell, indexed by its age. -/
noncomputable def path (a : Cell) (ω : Ω) (u : ℝ≥0) : ℝ≥0∞ :=
  Φ (data M x₀ D Φ a ω).2 (birth M x₀ D Φ a ω).toNNReal (D.noise a ω) u

/-- The cell `a` is **alive** at time `t`: born at or before `t` and neither divided nor dead. -/
def alive (t : ℝ≥0) (a : Cell) (ω : Ω) : Prop :=
  birth M x₀ D Φ a ω ≤ t ∧ (t : ℝ≥0∞) < birth M x₀ D Φ a ω + lifetime M D a ω

/-- The load at time `t` of the cell `a`, used for living cells. -/
noncomputable def load (t : ℝ≥0) (a : Cell) (ω : Ω) : ℝ≥0∞ :=
  path M x₀ D Φ a ω (t - (birth M x₀ D Φ a ω).toNNReal)

/-- The **lineage** of a cell: the load at time `s` of the ancestor (the cell itself from its
birth on) of the cell `a`.

Source: Smadi (2023), Proposition 1.2 (the loads `X^u_s` of the ancestors of `u`). -/
noncomputable def lineage : Cell → Ω → ℝ≥0 → ℝ≥0∞
  | [], ω, s => path M x₀ D Φ [] ω s
  | c :: a, ω, s =>
    if birth M x₀ D Φ (c :: a) ω ≤ s then
      path M x₀ D Φ (c :: a) ω (s - (birth M x₀ D Φ (c :: a) ω).toNNReal)
    else lineage a ω s

/-- The **population** `Z_t = ∑_{u ∈ V_t} δ_{X^u_t}` at time `t`, a measure on loads in `[0, ∞]`.

Source: Smadi (2023), Section 1.4, Eq. (1.3). -/
noncomputable def empirical (t : ℝ≥0) (ω : Ω) : Measure ℝ≥0∞ :=
  Measure.sum fun a : Cell => open Classical in
    if alive M x₀ D Φ t a ω then Measure.dirac (load M x₀ D Φ t a ω) else 0

end Population

/-- The **typical cell**: the process `Y` on `(Ω, P)` solves the martingale problem of
`Model.lineageL` started at `x₀`, with the lysis reinfection rate `r (m s)` where `m s = E[Y_s]` is
the mean load of the typical cell, so that `m` is a fixed point of the mean-field closure.

Source: Smadi (2023), Proposition 1.2, Eq. (1.5). -/
structure IsLineageProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} (x₀ : ℝ≥0∞) (m : ℝ≥0 → ℝ≥0∞)
    (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ≥0∞) : Prop where
  /-- The process of the typical cell solves the martingale problem. -/
  martingale : IsMartingaleProcess (M.lineageL m) x₀ P Y
  /-- The mean load of the typical cell is `m`. -/
  mean : ∀ t, m t = ∫⁻ ω, Y t ω ∂P

/-- The **population** of the source: the drivers of the cells have the law of
`ν ⊗ Exp(1) ⊗ κ ⊗ Unif[0, 1]` for each cell and are independent for different cells; the loads
between divisions follow the flow `Φ` of the martingale problem with the lysis reinfection rate
`r (m t)`, where `m t = e^{-(b-d) t} E ⟨Z_t, Id⟩ ∈ [0, ∞]` is the mean quantity of parasites per
expected cell.

Source: Smadi (2023), Section 1.4 and Proposition 1.1. -/
structure IsPopulation (P : Measure Ω) (m : ℝ≥0 → ℝ≥0∞) (ν : Measure E) : Prop where
  /-- The probability space. -/
  prob : IsProbabilityMeasure P
  /-- The flow of the load dynamics. -/
  flow : IsFlow M m ν Φ
  /-- The law of the drivers of each cell. -/
  law : ∀ a : Cell, HasLaw (fun ω => (D.noise a ω, D.clock a ω, D.mark a ω, D.coin a ω))
    (ν.prod ((expMeasure 1).prod (M.κ.prod (volume.restrict (Icc (0 : ℝ) 1))))) P
  /-- The drivers of different cells are independent. -/
  indep : iIndepFun (fun (a : Cell) ω => (D.noise a ω, D.clock a ω, D.mark a ω, D.coin a ω)) P
  /-- `m t = e^{-(b-d) t} E ⟨Z_t, Id⟩`. -/
  mean : ∀ t : ℝ≥0, m t = ENNReal.ofReal (Real.exp (-((M.b : ℝ) - M.d) * t)) *
    ∫⁻ ω, ∑' a : Cell, open Classical in
      (if Population.alive M x₀ D Φ t a ω then Population.load M x₀ D Φ t a ω else 0) ∂P

end Domains.Biology.Ecology.ParasiteLoadPopulation
