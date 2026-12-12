/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Liley mean field model of the EEG on a periodic domain

The mean field model of the neocortex of Liley et al., as analysed by Shirani, Haddad and
de la Llave, on the periodic domain `Ω = (0, per)²`. For the excitatory (`E = 0`) and inhibitory
(`I = 1`) populations `X`, it has the mean soma membrane potentials `v_X`, the synaptic activities
`i_YX` of the synapses of type `Y` onto the population `X`, the long-range cortico-cortical pulse
densities `w_Y` (excitatory fibres onto the population `Y`) and the subcortical inputs `g_YX`:

* `τ_X ∂ₜ v_X + v_X = (V_EX - v_X) / |V_EX| · i_EX + (V_IX - v_X) / |V_IX| · i_IX`,
* `(∂ₜ + γ_YX)² i_YX = e Υ_YX γ_YX [N_YX f_Y(v_Y) + 1_{Y = E} w_X + g_YX]`,
* `[(∂ₜ + ν Λ_Y)² - (3/2) ν² Δ] w_Y = ν² Λ_Y² M_Y f_E(v_E)`,

with the sigmoids `f_X(u) = F_X / (1 + exp (-√2 (u - μ_X) / σ_X))`.

## Conventions

* Functions on `Ω` are functions `E 2 → ℝ` whose values outside the open cell `(0, per)²` (`cell`)
  do not matter. `L²(Ω)` is `L²` of the cell, and `H^k_per(Ω)` consists of the functions that agree
  on the cell with a function periodic in each coordinate with period `per` (`IsPeriodic`) that
  is in `H^k` of the open neighbourhood `patch` of the closed cell (`MemPer`), with the norm of
  `H^k(cell)` (`perNorm`); the norm on the larger patch is equivalent to it.
* A time-dependent function is a map `ℝ → E 2 → ℝ` (`f t` is its profile at time `t`) and the
  spaces of `MathlibExt.Analysis.PDE.CylinderSobolev` are used.
* A solution carries, besides `v`, `i` and `w`, their time derivatives that the equations
  need (`Solution`).
* `IsWeakSolution` is the weak formulation of the source (Definition 4.2): `v` and `i` are
  `H¹` and `H²` in time with values in `L²`, so their equations hold almost everywhere; the
  equation of `w` is tested against smooth periodic functions, which is the same as testing
  against `H¹_per`, with the integrated form of `⟨∂ₜ² w, h⟩`, which also fixes `∂ₜ w (0)`.
* `IsStrongSolution` is the strong formulation (Definition 4.3).

## Main definitions

* `Params`, `Params.IsValid`, `Params.f`: the parameters, their positivity and signs, and the firing
  rates. * `State`, `State.edist`: the phase space `L²×L²×L²×H¹_per×L²` of the weak solutions (and
  the strong one) with its distance. * `Solution`, `IsWeakSolution`, `IsStrongSolution`,
  `Solution.state`, `Solution.shift`: the solution notions. * `inputCone`, `synapticCone`,
  `waveRegion`, `bioRegion`: the sets `D_g`, `D_i`, `D_w⁰` and `D_Bio` of the source. *
  `weakPhaseSet`, `strongPhaseSet`: the sets `D_w` and `D_s` of initial data whose solutions keep `i
  ≥ 0` and `w ≥ 0`. * `IsAbsorbingSet`, `IsEquilibrium`, `IsCompactGlobalAttractor`.

## References

* F. Shirani, W. M. Haddad, R. de la Llave, *On the global dynamics of an electroencephalographic
  mean field model of the neocortex*, SIAM J. Appl. Dyn. Syst. 16 (2017), 1969–2029,
  <https://doi.org/10.1137/16m1098577>; numbering of arXiv:1610.03140v2: Table 1, Definitions 4.2
  and 4.3, Theorems 4.5, 4.7, 6.2, 6.3, 7.5, Propositions 5.1–5.6, Remark 5.7 and (5.15),
  (5.21)–(5.25).
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.LileyMeanField

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev

/-- The population index: `0` is the excitatory and `1` the inhibitory population. -/
abbrev Pop := Fin 2

/-- The parameters of the model on the periodic domain `(0, per)²`: the time constants `τ`, the
firing-rate maxima `F`, the standard deviations `σ` and the thresholds `μ` of the populations
`X`; the reversal potentials `V Y X` of the synapses of type `Y` onto `X`; the decay rates `γ`, the
gains `Υ` and the numbers `N` of local connections of `i Y X`; the numbers `M` and decay scales
`Λ` of the cortico-cortical connections onto `Y`; and the conduction velocity `ν`. -/
structure Params where
  /-- The period of the domain `Ω = (0, per)²`. -/
  per : ℝ
  /-- The conduction velocity `ν`. -/
  ν : ℝ
  /-- The membrane time constants `τ_X`. -/
  τ : Pop → ℝ
  /-- The maximal firing rates `F_X`. -/
  F : Pop → ℝ
  /-- The standard deviations `σ_X` of the firing thresholds. -/
  σ : Pop → ℝ
  /-- The firing thresholds `μ_X`. -/
  μ : Pop → ℝ
  /-- The reversal potentials `V_YX`. -/
  V : Pop → Pop → ℝ
  /-- The decay rates `γ_YX` of the synaptic activities. -/
  γ : Pop → Pop → ℝ
  /-- The gains `Υ_YX` of the synapses. -/
  Υ : Pop → Pop → ℝ
  /-- The numbers `N_YX` of local connections. -/
  N : Pop → Pop → ℝ
  /-- The numbers `M_Y` of cortico-cortical connections. -/
  M : Pop → ℝ
  /-- The decay scales `Λ_Y` of the cortico-cortical connectivities. -/
  Λ : Pop → ℝ

/-- The **valid parameters** (positivity and signs): the period, the velocity and all the time
constants, rates, gains and numbers of connections are positive, and the reversal potentials `V_EX`
are positive and `V_IX` negative. -/
structure Params.IsValid (p : Params) : Prop where
  /-- `per > 0`. -/
  per_pos : 0 < p.per
  /-- `ν > 0`. -/
  ν_pos : 0 < p.ν
  /-- `τ_X, F_X, σ_X > 0`. -/
  pop_pos : ∀ X, 0 < p.τ X ∧ 0 < p.F X ∧ 0 < p.σ X
  /-- `γ_YX, Υ_YX, N_YX > 0`. -/
  syn_pos : ∀ Y X, 0 < p.γ Y X ∧ 0 < p.Υ Y X ∧ 0 < p.N Y X
  /-- `M_Y, Λ_Y > 0`. -/
  cort_pos : ∀ Y, 0 < p.M Y ∧ 0 < p.Λ Y
  /-- `V_EX > 0 > V_IX`. -/
  V_sign : ∀ X, 0 < p.V 0 X ∧ p.V 1 X < 0

/-- The **firing rate** of the population `X` at the mean potential `u`,
`f_X(u) = F_X / (1 + exp (-√2 (u - μ_X) / σ_X))`. -/
noncomputable def Params.f (p : Params) (X : Pop) (u : ℝ) : ℝ :=
  p.F X / (1 + Real.exp (-(Real.sqrt 2 * (u - p.μ X) / p.σ X)))

-- The firing rate is positive for valid parameters.
theorem Params.f_pos {p : Params} (hp : p.IsValid) (X : Pop) (u : ℝ) : 0 < p.f X u :=
  div_pos (hp.pop_pos X).2.1 (by positivity)

-- The firing rate is less than its maximum `F_X` for valid parameters.
theorem Params.f_lt {p : Params} (hp : p.IsValid) (X : Pop) (u : ℝ) : p.f X u < p.F X := by
  unfold Params.f
  exact div_lt_self (hp.pop_pos X).2.1 (by linarith [Real.exp_pos (-(Real.sqrt 2 * (u - p.μ X) /
    p.σ X))])

/-- The **open cell** `(0, per)²` of the periodic domain. -/
def cell (per : ℝ) : Set (E 2) :=
  {x | ∀ i, x i ∈ Ioo 0 per}

/-- The open neighbourhood `(-per, 2 per)²` of the closed cell, on which the periodic regularity
of a function is tested. -/
def patch (per : ℝ) : Set (E 2) :=
  {x | ∀ i, x i ∈ Ioo (-per) (2 * per)}

/-- A function on the plane is **periodic** with period `per` in each coordinate. -/
def IsPeriodic (per : ℝ) (f : E 2 → ℝ) : Prop :=
  ∀ x (i : Fin 2), f (x + EuclideanSpace.single i per) = f x

/-- The class `H^k_per(Ω)`: the functions that agree almost everywhere on the cell with a periodic
function that is in `H^k` of the neighbourhood `patch` of the cell, so that its weak derivatives
exist across the boundary of the cell. -/
def MemPer (per : ℝ) (k : ℕ) (f : E 2 → ℝ) : Prop :=
  ∃ F : E 2 → ℝ, IsPeriodic per F ∧ (∀ᵐ x ∂volume.restrict (cell per), F x = f x) ∧
    MemSobolevOn k 2 (patch per) F

/-- The norm `‖f‖_{H^k(Ω)}` of a periodic function, that of `H^k` of the open cell. -/
noncomputable def perNorm (per : ℝ) (k : ℕ) (f : E 2 → ℝ) : ℝ≥0∞ :=
  sobolevNorm k 2 (cell per) f

/-- A function in `L²(Ω)`: in `L²` of the open cell. -/
def MemL2 (per : ℝ) (f : E 2 → ℝ) : Prop :=
  MemSobolevOn 0 2 (cell per) f

/-- The class `H¹(0, T; L²(Ω))` with the weak time derivative `df`, contained in
`C([0, T]; L²(Ω))`: `f` and `df` are in `L²(0, T; L²(Ω))`, `df` is the weak time derivative of `f`,
and `f` is continuous in time with values in `L²(Ω)`. -/
def IsH1L2 (per T : ℝ) (f df : ℝ → E 2 → ℝ) : Prop :=
  MemLqSobolev 2 0 2 T (cell per) f ∧ MemLqSobolev 2 0 2 T (cell per) df ∧
    IsWeakTimeDerivOn T (cell per) f df ∧ MemCSobolev 0 T (cell per) f

/-- The **state** of the model: the values at one time of the potentials `v`, the synaptic
activities `i` and their time derivatives `di`, and the pulse densities `w` and their time
derivatives `dw`. The weak phase space is `L² × L² × L² × H¹_per × L²`. -/
structure State where
  /-- The potentials `v_X`. -/
  v : Pop → E 2 → ℝ
  /-- The synaptic activities `i_YX`. -/
  i : Pop → Pop → E 2 → ℝ
  /-- The time derivatives of the synaptic activities. -/
  di : Pop → Pop → E 2 → ℝ
  /-- The pulse densities `w_Y`. -/
  w : Pop → E 2 → ℝ
  /-- The time derivatives of the pulse densities. -/
  dw : Pop → E 2 → ℝ

/-- The state `a - b`. -/
def State.sub (a b : State) : State where
  v X := a.v X - b.v X
  i Y X := a.i Y X - b.i Y X
  di Y X := a.di Y X - b.di Y X
  w Y := a.w Y - b.w Y
  dw Y := a.dw Y - b.dw Y

/-- The state with all components zero. -/
def State.zero : State where
  v _ := 0
  i _ _ := 0
  di _ _ := 0
  w _ := 0
  dw _ := 0

/-- The **norm** of a state: the sum of the `L²(Ω)` norms of `v`, `i`, `di` and `dw` and of the
`H¹(Ω)` norms of `w`. -/
noncomputable def State.enorm (per : ℝ) (u : State) : ℝ≥0∞ :=
  ∑ X, perNorm per 0 (u.v X) + ∑ Y, ∑ X, (perNorm per 0 (u.i Y X) + perNorm per 0 (u.di Y X)) +
    ∑ Y, (perNorm per 1 (u.w Y) + perNorm per 0 (u.dw Y))

-- The zero state has norm `0`.
theorem State.enorm_zero (per : ℝ) : State.zero.enorm per = 0 := by
  simp [State.enorm, State.zero, perNorm, sobolevNorm_zero]

/-- The **distance** between two states, the norm of their difference. -/
noncomputable def State.edist (per : ℝ) (a b : State) : ℝ≥0∞ :=
  (a.sub b).enorm per

/-- The weak initial data: `v₀, i₀, i₀', w₀'` in `L²(Ω)` and `w₀` in `H¹_per(Ω)`. -/
def State.IsWeakData (per : ℝ) (u : State) : Prop :=
  (∀ X, MemL2 per (u.v X)) ∧ (∀ Y X, MemL2 per (u.i Y X) ∧ MemL2 per (u.di Y X)) ∧
    ∀ Y, MemPer per 1 (u.w Y) ∧ MemL2 per (u.dw Y)

/-- The strong initial data: `v₀, i₀, i₀'` in `L²(Ω)`, `w₀` in `H²_per(Ω)` and `w₀'` in
`H¹_per(Ω)`. -/
def State.IsStrongData (per : ℝ) (u : State) : Prop :=
  (∀ X, MemL2 per (u.v X)) ∧ (∀ Y X, MemL2 per (u.i Y X) ∧ MemL2 per (u.di Y X)) ∧
    ∀ Y, MemPer per 2 (u.w Y) ∧ MemPer per 1 (u.dw Y)

/-- A **solution** on `[0, T]`: the potentials `v` and their time derivatives `dv`, the synaptic
activities `i` with their first and second time derivatives `di` and `ddi`, the pulse densities
`w` with their first and second time derivatives `dw` and `ddw` and their spatial Laplacians
`lapw`. The last two are used by strong solutions only. -/
structure Solution where
  /-- The potentials `v_X`. -/
  v : Pop → ℝ → E 2 → ℝ
  /-- Their time derivatives. -/
  dv : Pop → ℝ → E 2 → ℝ
  /-- The synaptic activities `i_YX`. -/
  i : Pop → Pop → ℝ → E 2 → ℝ
  /-- Their first time derivatives. -/
  di : Pop → Pop → ℝ → E 2 → ℝ
  /-- Their second time derivatives. -/
  ddi : Pop → Pop → ℝ → E 2 → ℝ
  /-- The pulse densities `w_Y`. -/
  w : Pop → ℝ → E 2 → ℝ
  /-- Their first time derivatives. -/
  dw : Pop → ℝ → E 2 → ℝ
  /-- Their second time derivatives (strong solutions). -/
  ddw : Pop → ℝ → E 2 → ℝ
  /-- Their Laplacians (strong solutions). -/
  lapw : Pop → ℝ → E 2 → ℝ

/-- The state of a solution at the time `t`. -/
def Solution.state (s : Solution) (t : ℝ) : State where
  v X := s.v X t
  i Y X := s.i Y X t
  di Y X := s.di Y X t
  w Y := s.w Y t
  dw Y := s.dw Y t

/-- The solution shifted in time by `t₀`: the profiles at the times `t + t₀`. -/
def Solution.shift (s : Solution) (t₀ : ℝ) : Solution where
  v X t := s.v X (t + t₀)
  dv X t := s.dv X (t + t₀)
  i Y X t := s.i Y X (t + t₀)
  di Y X t := s.di Y X (t + t₀)
  ddi Y X t := s.ddi Y X (t + t₀)
  w Y t := s.w Y (t + t₀)
  dw Y t := s.dw Y (t + t₀)
  ddw Y t := s.ddw Y (t + t₀)
  lapw Y t := s.lapw Y (t + t₀)

/-- The solutions `s` and `s'` agree almost everywhere on the cylinder `(0, T) × Ω`: their
potentials, synaptic activities and pulse densities do. -/
def Solution.AEEq (per T : ℝ) (s s' : Solution) : Prop :=
  (∀ X, ∀ᵐ p ∂volume.restrict (cylinder T (cell per)), s.v X p.1 p.2 = s'.v X p.1 p.2) ∧
    (∀ Y X, ∀ᵐ p ∂volume.restrict (cylinder T (cell per)), s.i Y X p.1 p.2 = s'.i Y X p.1 p.2) ∧
    ∀ Y, ∀ᵐ p ∂volume.restrict (cylinder T (cell per)), s.w Y p.1 p.2 = s'.w Y p.1 p.2

/-- The **`v`-equations** hold almost everywhere on `(0, T) × Ω`. -/
def Solution.SolvesV (p : Params) (T : ℝ) (s : Solution) : Prop :=
  ∀ X, ∀ᵐ q ∂volume.restrict (cylinder T (cell p.per)),
    p.τ X * s.dv X q.1 q.2 + s.v X q.1 q.2 =
      (p.V 0 X - s.v X q.1 q.2) / |p.V 0 X| * s.i 0 X q.1 q.2 +
        (p.V 1 X - s.v X q.1 q.2) / |p.V 1 X| * s.i 1 X q.1 q.2

/-- The **`i`-equations** hold almost everywhere on `(0, T) × Ω`, with the subcortical input
`g Y X`. -/
def Solution.SolvesI (p : Params) (T : ℝ) (g : Pop → Pop → ℝ → E 2 → ℝ) (s : Solution) : Prop :=
  ∀ Y X, ∀ᵐ q ∂volume.restrict (cylinder T (cell p.per)),
    s.ddi Y X q.1 q.2 + 2 * p.γ Y X * s.di Y X q.1 q.2 + p.γ Y X ^ 2 * s.i Y X q.1 q.2 =
      Real.exp 1 * p.Υ Y X * p.γ Y X *
        (p.N Y X * p.f Y (s.v Y q.1 q.2) + (if Y = 0 then s.w X q.1 q.2 else 0) + g Y X q.1 q.2)

/-- The **initial values** of a solution: those of `v`, `i`, `di` and `w` (the continuous
representatives agree with the data almost everywhere on `Ω`). -/
def Solution.HasInitialValues (p : Params) (s : Solution) (u₀ : State) : Prop :=
  (∀ X, ∀ᵐ x ∂volume.restrict (cell p.per), s.v X 0 x = u₀.v X x) ∧
    (∀ Y X, (∀ᵐ x ∂volume.restrict (cell p.per), s.i Y X 0 x = u₀.i Y X x) ∧
      ∀ᵐ x ∂volume.restrict (cell p.per), s.di Y X 0 x = u₀.di Y X x) ∧
    ∀ Y, ∀ᵐ x ∂volume.restrict (cell p.per), s.w Y 0 x = u₀.w Y x

/-- The **weak form of the `w`-equations**, tested against smooth periodic functions `h` (which is
the same as testing against `H¹_per(Ω)`, by density) and integrated in time from `0`: for every
`t ∈ [0, T]`,
`(∂ₜ w_Y (t), h) - (w₀', h) = ∫₀ᵗ [-2 ν Λ_Y (∂ₜ w_Y, h) + (3/2) ν² (w_Y, Δ h) - ν² Λ_Y² (w_Y, h)
+ ν² Λ_Y² M_Y (f_E(v_E), h)] ds`,
where `(·, ·)` is the `L²(Ω)` inner product and `(w_Y, Δ h) = - (∇ w_Y, ∇ h)`. It is the equality
`⟨∂ₜ² w, h⟩ + 2 ν Λ (∂ₜ w, h) + (3/2) ν² (∇ w, ∇ h) + ν² Λ² (w, h) = ν² Λ² M (f(v), h)` of
the source in the dual of `H¹_per(Ω)`, with the initial value `∂ₜ w (0) = w₀'`. -/
def Solution.SolvesWWeak (p : Params) (T : ℝ) (s : Solution) (u₀ : State) : Prop :=
  ∀ Y, ∀ h : E 2 → ℝ, ContDiff ℝ ∞ h → IsPeriodic p.per h → ∀ t ∈ Icc 0 T,
    (∫ x in cell p.per, s.dw Y t x * h x) - ∫ x in cell p.per, u₀.dw Y x * h x =
      ∫ r in (0 : ℝ)..t,
        (-2 * p.ν * p.Λ Y * ∫ x in cell p.per, s.dw Y r x * h x +
          3 / 2 * p.ν ^ 2 * ∫ x in cell p.per,
            s.w Y r x * ∑ j, partialDeriv j (partialDeriv j h) x -
          p.ν ^ 2 * p.Λ Y ^ 2 * ∫ x in cell p.per, s.w Y r x * h x +
          p.ν ^ 2 * p.Λ Y ^ 2 * p.M Y * ∫ x in cell p.per, p.f 0 (s.v 0 r x) * h x)

/-- An **`Ω`-periodic weak solution** on `[0, T]` of the model with the subcortical input `g` and
the initial data `u₀` (Definition 4.2 of the source). The potentials `v` and the synaptic
activities `i` and `di` are `H¹(0, T; L²(Ω))`, `v` and `i` solve their equations almost
everywhere, `w ∈ L²(0, T; H¹_per(Ω))` has `∂ₜ w ∈ L²(0, T; L²(Ω))` and the weak form of its
equation, and the initial values are those of `u₀`. The continuity `w ∈ C([0, T]; H¹_per(Ω))` and
`∂ₜ w ∈ C([0, T]; L²(Ω))` of Proposition 4.6 (4.40) is required, so that `w` and `∂ₜ w` have a
value in the phase space at every time `t`. -/
def IsWeakSolution (p : Params) (T : ℝ) (g : Pop → Pop → ℝ → E 2 → ℝ) (u₀ : State)
    (s : Solution) : Prop :=
  (∀ X, IsH1L2 p.per T (s.v X) (s.dv X)) ∧
    (∀ Y X, IsH1L2 p.per T (s.i Y X) (s.di Y X) ∧ IsH1L2 p.per T (s.di Y X) (s.ddi Y X)) ∧
    (∀ Y, (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemPer p.per 1 (s.w Y t)) ∧
      MemLqSobolev 2 1 2 T (cell p.per) (s.w Y) ∧ IsH1L2 p.per T (s.w Y) (s.dw Y) ∧
      MemCSobolev 1 T (cell p.per) (s.w Y) ∧ MemCSobolev 0 T (cell p.per) (s.dw Y)) ∧
    s.SolvesV p T ∧ s.SolvesI p T g ∧ s.SolvesWWeak p T u₀ ∧ s.HasInitialValues p u₀

/-- An **`Ω`-periodic strong solution** on `[0, T]` (Definition 4.3 of the source): a weak solution
with `w ∈ L²(0, T; H²_per(Ω))`, `∂ₜ w ∈ L²(0, T; H¹_per(Ω))` and `∂ₜ² w ∈ L²(0, T; L²(Ω))`, whose
`w`-equation holds almost everywhere on `(0, T) × Ω`, `Δ w` being the weak Laplacian. The continuity
`w ∈ C([0, T]; H²_per(Ω))` and `∂ₜ w ∈ C([0, T]; H¹_per(Ω))` of Proposition 4.8 (4.48) is required,
so that `w` and `∂ₜ w` have a value in the strong phase space at every time `t`. -/
def IsStrongSolution (p : Params) (T : ℝ) (g : Pop → Pop → ℝ → E 2 → ℝ) (u₀ : State)
    (s : Solution) : Prop :=
  (∀ X, IsH1L2 p.per T (s.v X) (s.dv X)) ∧
    (∀ Y X, IsH1L2 p.per T (s.i Y X) (s.di Y X) ∧ IsH1L2 p.per T (s.di Y X) (s.ddi Y X)) ∧
    (∀ Y, (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemPer p.per 2 (s.w Y t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemPer p.per 1 (s.dw Y t)) ∧
      MemLqSobolev 2 2 2 T (cell p.per) (s.w Y) ∧ MemLqSobolev 2 1 2 T (cell p.per) (s.dw Y) ∧
      IsH1L2 p.per T (s.w Y) (s.dw Y) ∧ IsH1L2 p.per T (s.dw Y) (s.ddw Y) ∧
      MemCSobolev 2 T (cell p.per) (s.w Y) ∧ MemCSobolev 1 T (cell p.per) (s.dw Y) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ F : E 2 → ℝ, IsPeriodic p.per F ∧
        (∀ᵐ x ∂volume.restrict (cell p.per), F x = s.w Y t x) ∧
        IsWeakLaplacianOn (patch p.per) F (s.lapw Y t)) ∧
      ∀ᵐ q ∂volume.restrict (cylinder T (cell p.per)),
        s.ddw Y q.1 q.2 + 2 * p.ν * p.Λ Y * s.dw Y q.1 q.2 + p.ν ^ 2 * p.Λ Y ^ 2 * s.w Y q.1 q.2 -
          3 / 2 * p.ν ^ 2 * s.lapw Y q.1 q.2 =
          p.ν ^ 2 * p.Λ Y ^ 2 * p.M Y * p.f 0 (s.v 0 q.1 q.2)) ∧
    s.SolvesV p T ∧ s.SolvesI p T g ∧ s.HasInitialValues p u₀ ∧
    ∀ Y, ∀ᵐ x ∂volume.restrict (cell p.per), s.dw Y 0 x = u₀.dw Y x

/-- The subcortical input `g` of the cone `D_g`: nonnegative and in `L²(Ω)`.

Source: Shirani–Haddad–de la Llave (2017), (5.21). -/
def inputCone (per : ℝ) (g : Pop → Pop → E 2 → ℝ) : Prop :=
  ∀ Y X, MemL2 per (g Y X) ∧ ∀ᵐ x ∂volume.restrict (cell per), 0 ≤ g Y X x

/-- The cone `D_i` of the synaptic activities and their time derivatives: pairs `(ℓ, ℓ')` in
`L²(Ω) × L²(Ω)` with `ℓ ≥ 0` and `ℓ' + Γ ℓ ≥ 0` almost everywhere, with `Γ` the diagonal matrix of
the decay rates `γ_YX`.

Source: Shirani–Haddad–de la Llave (2017), (5.22). -/
def synapticCone (p : Params) (i di : Pop → Pop → E 2 → ℝ) : Prop :=
  (∀ Y X, MemL2 p.per (i Y X) ∧ MemL2 p.per (di Y X)) ∧
    ∀ Y X, ∀ᵐ x ∂volume.restrict (cell p.per), 0 ≤ i Y X x ∧ 0 ≤ di Y X x + p.γ Y X * i Y X x

/-- The **wave region** `D_w⁰` of pairs `(w₀, w₀')` in `W^{1,∞}_per(Ω) × L^∞(Ω)`: `w₀' + ν Λ w₀ ≥ 0`
almost everywhere and `W(y) + ∂_y W(y) · (y - x) ≥ 0` for almost every `x ∈ Ω`, almost every
`y ∈ B(x, t)` and every `t > 0`, where `W` is the periodic extension of `w₀` to the plane and
`∂_y W` its weak gradient. The source states the region for `t ∈ (0, T]` for a fixed horizon `T`;
the condition for every `t > 0` is the page's reading, the region for every horizon. For every
`t > 0` it holds only if `∇ W = 0` almost everywhere (letting `y` run over the periodic translates
of a point shows that each partial derivative vanishes), that is, only for constant `w₀`
(derived here).

Source: Shirani–Haddad–de la Llave (2017), (5.15). -/
def waveRegion (p : Params) (w w' : Pop → E 2 → ℝ) : Prop :=
  ∀ Y, ∃ W : E 2 → ℝ, ∃ dW : Fin 2 → E 2 → ℝ, IsPeriodic p.per W ∧
    (∀ᵐ x ∂volume.restrict (cell p.per), W x = w Y x) ∧
    (∀ j, IsWeakDerivOn univ (Pi.single j 1) W (dW j)) ∧
    (∃ C : ℝ, ∀ᵐ x ∂volume.restrict (cell p.per),
      |W x| ≤ C ∧ |w' Y x| ≤ C ∧ ∀ j, |dW j x| ≤ C) ∧
    (∀ᵐ x ∂volume.restrict (cell p.per), 0 ≤ w' Y x + p.ν * p.Λ Y * w Y x) ∧
    ∀ᵐ x ∂volume.restrict (cell p.per), ∀ t : ℝ, 0 < t →
      ∀ᵐ y ∂volume.restrict (Metric.ball x t), 0 ≤ W y + ∑ j, dW j y * (y j - x j)

/-- The **biophysical region** `D_Bio = L² × D_i × D_w⁰` of states.

Source: Shirani–Haddad–de la Llave (2017), (5.24). -/
def bioRegion (p : Params) (u : State) : Prop :=
  (∀ X, MemL2 p.per (u.v X)) ∧ synapticCone p u.i u.di ∧ waveRegion p u.w u.dw

/-- The solution `s` keeps the synaptic activities `i` and the pulse densities `w` nonnegative
almost everywhere on `Ω` at every time `t ∈ [0, T]`. -/
def Solution.IsNonneg (per T : ℝ) (s : Solution) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, (∀ Y X, ∀ᵐ x ∂volume.restrict (cell per), 0 ≤ s.i Y X t x) ∧
    ∀ Y, ∀ᵐ x ∂volume.restrict (cell per), 0 ≤ s.w Y t x

/-- The input `g` constant in time. -/
def constInput (g : Pop → Pop → E 2 → ℝ) : Pop → Pop → ℝ → E 2 → ℝ :=
  fun Y X _ => g Y X

/-- The **weak phase set** `D_w`: the weak initial data from which the weak solution with the
time-independent input `g` keeps `i ≥ 0` and `w ≥ 0` almost everywhere for all times.

Source: Shirani–Haddad–de la Llave (2017), (5.25). -/
def weakPhaseSet (p : Params) (g : Pop → Pop → E 2 → ℝ) : Set State :=
  {u | u.IsWeakData p.per ∧ ∀ T : ℝ, 0 < T → ∀ s : Solution,
    IsWeakSolution p T (constInput g) u s → s.IsNonneg p.per T}

/-- The **strong phase set** `D_s`: as `weakPhaseSet` for the strong data and strong solutions.

Source: Shirani–Haddad–de la Llave (2017), (5.25). -/
def strongPhaseSet (p : Params) (g : Pop → Pop → E 2 → ℝ) : Set State :=
  {u | u.IsStrongData p.per ∧ ∀ T : ℝ, 0 < T → ∀ s : Solution,
    IsStrongSolution p T (constInput g) u s → s.IsNonneg p.per T}

/-- A set of states is **bounded**: its elements have norms bounded by a constant. -/
def IsBoundedStates (per : ℝ) (A : Set State) : Prop :=
  ∃ R : ℝ≥0, ∀ u ∈ A, u.enorm per ≤ R

/-- A set of states is **sequentially closed** for the state distance. -/
def IsSeqClosedStates (per : ℝ) (A : Set State) : Prop :=
  ∀ (u : ℕ → State) (a : State), (∀ n, u n ∈ A) →
    Tendsto (fun n => State.edist per (u n) a) atTop (𝓝 0) → a ∈ A

/-- A set of states is **sequentially compact** for the state distance. -/
def IsSeqCompactStates (per : ℝ) (A : Set State) : Prop :=
  ∀ u : ℕ → State, (∀ n, u n ∈ A) → ∃ a ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun n => State.edist per (u (φ n)) a) atTop (𝓝 0)

/-- `B₀` is an **absorbing set** in the phase set `D` for the solution notion `IsSol` (weak or
strong, with a time-independent input): `B₀ ⊆ D` is bounded, and for every bounded set `A ⊆ D` there
is `t₀ > 0` such that every solution that starts in `A` is in `B₀` at all times `t ≥ t₀`.

Source: Shirani–Haddad–de la Llave (2017), Definition 6.1. -/
def IsAbsorbingSet (per : ℝ) (IsSol : ℝ → State → Solution → Prop) (D B₀ : Set State) : Prop :=
  B₀ ⊆ D ∧ IsBoundedStates per B₀ ∧ ∀ A ⊆ D, IsBoundedStates per A →
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ≥ t₀, ∀ u ∈ A, ∀ T ≥ t, ∀ s : Solution, IsSol T u s → s.state t ∈ B₀

/-- The smallest of the decay rates `γ_YX`. -/
noncomputable def Params.γmin (p : Params) : ℝ :=
  min (min (p.γ 0 0) (p.γ 0 1)) (min (p.γ 1 0) (p.γ 1 1))

/-- The largest of the decay rates `γ_YX`. -/
noncomputable def Params.γmax (p : Params) : ℝ :=
  max (max (p.γ 0 0) (p.γ 0 1)) (max (p.γ 1 0) (p.γ 1 1))

/-- The hypotheses of the existence of absorbing sets: `θ > 2 γ_min^{-3}` and
`(4/3) θ e² Υ_EE² γ_max (ν Λ_EE)^{-3} < 1`, `(4/3) θ e² Υ_EI² γ_max (ν Λ_EI)^{-3} < 1`.

Source: Shirani–Haddad–de la Llave (2017), Theorem 6.2. -/
def Params.AbsorbingHyp (p : Params) (θ : ℝ) : Prop :=
  2 * (p.γmin ^ 3)⁻¹ < θ ∧
    4 / 3 * θ * Real.exp 1 ^ 2 * p.Υ 0 0 ^ 2 * p.γmax * ((p.ν * p.Λ 0) ^ 3)⁻¹ < 1 ∧
    4 / 3 * θ * Real.exp 1 ^ 2 * p.Υ 0 1 ^ 2 * p.γmax * ((p.ν * p.Λ 1) ^ 3)⁻¹ < 1

/-- The ranges of Table 1 of the source for the parameters in `AbsorbingHyp`:
`γ_EE, γ_EI ∈ [100, 1000]`, `γ_IE, γ_II ∈ [10, 500]`, `Υ_EE, Υ_EI ∈ [0.1, 2]`,
`ν ∈ [100, 1000]` and `Λ_EE, Λ_EI ∈ [0.1, 1]`. -/
def Params.InTable1Ranges (p : Params) : Prop :=
  p.γ 0 0 ∈ Icc (100 : ℝ) 1000 ∧ p.γ 0 1 ∈ Icc (100 : ℝ) 1000 ∧
    p.γ 1 0 ∈ Icc (10 : ℝ) 500 ∧ p.γ 1 1 ∈ Icc (10 : ℝ) 500 ∧
    p.Υ 0 0 ∈ Icc (0.1 : ℝ) 2 ∧ p.Υ 0 1 ∈ Icc (0.1 : ℝ) 2 ∧
    p.ν ∈ Icc (100 : ℝ) 1000 ∧ p.Λ 0 ∈ Icc (0.1 : ℝ) 1 ∧ p.Λ 1 ∈ Icc (0.1 : ℝ) 1

/-- The state of the constant solution with the profile `u` and zero time derivatives. -/
def constSolution (u : State) : Solution where
  v X _ := u.v X
  dv _ _ := 0
  i Y X _ := u.i Y X
  di _ _ _ := 0
  ddi _ _ _ := 0
  w Y _ := u.w Y
  dw _ _ := 0
  ddw _ _ := 0
  lapw _ _ := 0

/-- An **equilibrium** of the model with the time-independent input `g`: a state `(v, i, 0, w, 0)`
with weak data whose constant solution is a weak solution on every `[0, T]`. -/
def IsEquilibrium (p : Params) (g : Pop → Pop → E 2 → ℝ) (u : State) : Prop :=
  u.IsWeakData p.per ∧ (∀ Y X, u.di Y X = 0) ∧ (∀ Y, u.dw Y = 0) ∧
    ∀ T : ℝ, 0 < T → IsWeakSolution p T (constInput g) u (constSolution u)

/-- `A` is a **compact global attractor** in the phase set `D` for the weak solutions with the
time-independent input `g`: `A ⊆ D` is sequentially compact, invariant (the solutions that start in
`A` stay in `A`, and every state of `A` is the state of a solution that starts in `A`, at each
time) and attracts every bounded subset of `D`.

Source: Shirani–Haddad–de la Llave (2017), Definitions 7.1 and 7.2 (global attractors of
semigroups). -/
def IsCompactGlobalAttractor (p : Params) (g : Pop → Pop → E 2 → ℝ) (D A : Set State) : Prop :=
  A ⊆ D ∧ IsSeqCompactStates p.per A ∧
    (∀ t ≥ (0 : ℝ), (∀ u ∈ A, ∀ T ≥ t, ∀ s : Solution,
        IsWeakSolution p T (constInput g) u s → s.state t ∈ A) ∧
      ∀ a ∈ A, ∃ u ∈ A, ∃ T ≥ t, ∃ s : Solution,
        IsWeakSolution p T (constInput g) u s ∧ State.edist p.per (s.state t) a = 0) ∧
    ∀ B ⊆ D, IsBoundedStates p.per B → ∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ u ∈ B,
      ∀ T ≥ t, ∀ s : Solution, IsWeakSolution p T (constInput g) u s →
        ∃ a ∈ A, State.edist p.per (s.state t) a < ε

/-- One of the two inequalities of `Params.AbsorbingHyp`, for numbers in the ranges of Table 1. -/
private lemma absorbingHyp_term {θ Υ Γ x : ℝ} (hθ : 0 < θ) (hΥ : Υ ∈ Icc (0.1 : ℝ) 2)
    (hΓ₀ : 0 ≤ Γ) (hΓ : Γ ≤ 1000) (hx : 10 ≤ x) (hθ' : θ < 1 / 39.4083) :
    4 / 3 * θ * Real.exp 1 ^ 2 * Υ ^ 2 * Γ * (x ^ 3)⁻¹ < 1 := by
  have he : Real.exp 1 ^ 2 < 7.3890561 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    nlinarith
  have hx3 : (x ^ 3)⁻¹ ≤ (1000 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by nlinarith [sq_nonneg x, sq_nonneg (x - 10)])
  have hΥ2 : Υ ^ 2 ≤ 4 := by nlinarith [hΥ.1, hΥ.2]
  have hθ39 : θ * 39.4083 < 1 := by
    have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 39.4083)).1 hθ'
    exact this
  have hx3₀ : 0 ≤ (x ^ 3)⁻¹ := by
    have : 0 < x := by linarith
    positivity
  have he₀ : 0 ≤ Real.exp 1 ^ 2 := sq_nonneg _
  calc 4 / 3 * θ * Real.exp 1 ^ 2 * Υ ^ 2 * Γ * (x ^ 3)⁻¹
      ≤ 4 / 3 * θ * 7.3890561 * 4 * 1000 * (1000 : ℝ)⁻¹ := by
        gcongr
    _ < 1 := by nlinarith

/-- **The ranges of Table 1 satisfy the hypotheses of the absorbing sets.** For parameters with
`γ_EE, γ_EI ∈ [100, 1000]`, `γ_IE, γ_II ∈ [10, 500]`, `Υ_EE, Υ_EI ∈ [0.1, 2]`,
`ν ∈ [100, 1000]` and `Λ_EE, Λ_EI ∈ [0.1, 1]`, every `θ` with `0.002 < θ < 1 / 39.4083` satisfies
`AbsorbingHyp`: the left-hand sides of (i) and (ii) are at most `39.4083 θ` and
`2 γ_min^{-3} ≤ 0.002`.

Source: Shirani–Haddad–de la Llave (2017), Remark 6.4 (derived here; the source rounds the upper
bound for `θ` to `0.0254`, which exceeds `1 / 39.4083`). -/
theorem Params.absorbingHyp_of_ranges {p : Params} (h : p.InTable1Ranges) {θ : ℝ}
    (h₁ : 0.002 < θ) (h₂ : θ < 1 / 39.4083) : p.AbsorbingHyp θ := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, ⟨d₁, d₂⟩, ⟨e₁, e₂⟩, ⟨f₁, f₂⟩, ⟨g₁, g₂⟩, ⟨k₁, k₂⟩,
    ⟨l₁, l₂⟩⟩ := h
  have hmin : (10 : ℝ) ≤ p.γmin :=
    le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
  have hmax₀ : (0 : ℝ) ≤ p.γmax := le_max_of_le_left (le_max_of_le_left (by linarith))
  have hmax : p.γmax ≤ 1000 :=
    max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  have hθ : 0 < θ := by linarith
  refine ⟨?_, absorbingHyp_term hθ ⟨e₁, e₂⟩ hmax₀ hmax ?_ h₂,
    absorbingHyp_term hθ ⟨f₁, f₂⟩ hmax₀ hmax ?_ h₂⟩
  · have h3 : (10 : ℝ) ^ 3 ≤ p.γmin ^ 3 := pow_le_pow_left₀ (by norm_num) hmin 3
    have := inv_anti₀ (by norm_num) h3
    norm_num at this h₁ ⊢
    linarith
  · nlinarith
  · nlinarith

end Domains.Biology.Neuroscience.LileyMeanField
