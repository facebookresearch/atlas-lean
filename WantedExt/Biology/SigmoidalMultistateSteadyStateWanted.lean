/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Steady-state correspondence between sigmoidal ODEs and multistate networks

Steady states of the sigmoidal regulatory ODE `x' = D (fbar^n x - x)` against
fixed points of a multistate network `f`, following Veliz-Cuba et al.
-/

@[expose] public section

namespace WantedExt.Biology.SigmoidalMultistateSteadyStateWanted

open Filter
open scoped Topology

/-- The unit cube `[0, 1]^N` as a set of `Fin N → ℝ`, the state space of the
continuous model. -/
def unitCube (N : ℕ) : Set (Fin N → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc 0 1

/-- The discrete state space `S = ∏ j, {0, …, m j}` of the multistate network:
the level `x j` of coordinate `j` ranges over `Fin (m j + 1)`. -/
abbrev DiscState (N : ℕ) (m : Fin N → ℕ) := (j : Fin N) → Fin (m j + 1)

/-- The region `[x] ⊆ [0, 1]^N` of a discrete state: `y j` lies strictly between
the thresholds neighbouring the level `x j` (with `0` and `1` as outer bounds),
so `[0] = [0, k₁[`, `[ℓ] = ]k_ℓ, k_{ℓ+1}[` and `[m] = ]k_m, 1]` for strictly
increasing thresholds in `(0, 1)`. Every region lies in the cube, and no point
with `y j = k j i` lies in any region. -/
def regionSet {N : ℕ} {m : Fin N → ℕ} (k : (j : Fin N) → Fin (m j) → ℝ)
    (x : DiscState N m) : Set (Fin N → ℝ) :=
  {y | ∀ j, y j ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i : Fin (m j),
    (k j i < y j ↔ (i : ℕ) + 1 ≤ (x j : ℕ)) ∧
      (y j < k j i ↔ (x j : ℕ) ≤ (i : ℕ))}

/-- The threshold hyperplanes `{y | y j = k j i for some j, i}` in the ambient
space, unrestricted to the cube. -/
def thresholdSet {N : ℕ} {m : Fin N → ℕ} (k : (j : Fin N) → Fin (m j) → ℝ) :
    Set (Fin N → ℝ) :=
  {y | ∃ j i, y j = k j i}

/-- The regulatory vector field `y ↦ D (g y - y)` of the continuous model,
with `D` stored by its diagonal entries, arbitrary reals here; positivity of
the entries is imposed separately by `hD` in the correspondence theorem. -/
def odeField {N : ℕ} (D : Fin N → ℝ) (g : (Fin N → ℝ) → (Fin N → ℝ))
    (y : Fin N → ℝ) : Fin N → ℝ :=
  fun i => D i * (g y i - y i)

/-- Steady states of the ODE: points `s` with `odeField D g s = 0`. -/
def IsSteadyState {N : ℕ} (D : Fin N → ℝ) (g : (Fin N → ℝ) → (Fin N → ℝ))
    (s : Fin N → ℝ) : Prop :=
  odeField D g s = 0

/-- Interior point of `A` for the topology inherited from the subspace `Y`:
`p ∈ Y` with an open neighbourhood meeting `Y` inside `A`. -/
def IsRelInteriorPoint {N : ℕ} (Y A : Set (Fin N → ℝ)) (p : Fin N → ℝ) : Prop :=
  p ∈ Y ∧ ∃ U : Set (Fin N → ℝ), IsOpen U ∧ p ∈ U ∧ U ∩ Y ⊆ A

/-- Forward solutions of the autonomous ODE `x' = v x` relative to the state
set `X`: globally defined curves `ℝ → (Fin N → ℝ)` staying in `X` for all
`t ≥ 0`, with derivative `v (x t)` within `Set.Ici 0` at every `t ≥ 0`
(right derivative at `0`). -/
def IsForwardSolution {N : ℕ} (v : (Fin N → ℝ) → (Fin N → ℝ))
    (X : Set (Fin N → ℝ)) (x : ℝ → (Fin N → ℝ)) : Prop :=
  (∀ t, 0 ≤ t → x t ∈ X) ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt x (v (x t)) (Set.Ici 0) t

/-- Asymptotic stability of an equilibrium `s` of `x' = v x` relative to the
state set `X`: `s ∈ X` with `v s = 0`, Lyapunov stable and attracting for
globally defined forward solutions staying in `X` for all `t ≥ 0` (so only
initial conditions in `X` are considered). Maximal solutions escaping in finite
time are not quantified over. -/
def IsAsymptoticallyStable {N : ℕ} (v : (Fin N → ℝ) → (Fin N → ℝ))
    (X : Set (Fin N → ℝ)) (s : Fin N → ℝ) : Prop :=
  v s = 0 ∧ s ∈ X ∧
    (∀ ε > 0, ∃ r > 0, ∀ x : ℝ → (Fin N → ℝ), IsForwardSolution v X x →
      ‖x 0 - s‖ < r → ∀ t, 0 ≤ t → ‖x t - s‖ < ε) ∧
    (∃ r > 0, ∀ x : ℝ → (Fin N → ℝ), IsForwardSolution v X x →
      ‖x 0 - s‖ < r → Tendsto x atTop (𝓝 s))

/-- Condition (1): the limit point `L x` lies in `[f x]`, and on every compact
subset of each region `[x]` the sigmoidal maps converge uniformly to `L x`.
Limits in `n` are with `Filter.atTop` on `Fin M → ℕ`. -/
def HasRegionLimit {N M : ℕ} {m : Fin N → ℕ}
    (k : (j : Fin N) → Fin (m j) → ℝ)
    (f : DiscState N m → DiscState N m)
    (fbar : (Fin M → ℕ) → (Fin N → ℝ) → (Fin N → ℝ))
    (L : DiscState N m → (Fin N → ℝ)) : Prop :=
  (∀ x, L x ∈ regionSet k (f x)) ∧
    ∀ x : DiscState N m, ∀ C : Set (Fin N → ℝ),
      C ⊆ regionSet k x → IsCompact C →
      TendstoUniformlyOn (fun n => fbar n) (fun _ => L x)
        (atTop : Filter (Fin M → ℕ)) C

/-- Condition (2): each sigmoidal map is differentiable within the cube, and the
within-cube Jacobians `fderivWithin ℝ (fbar n) (unitCube N)` tend uniformly to
`0` on compact subsets of each region. At boundary points this is the one-sided
derivative supplied by `DifferentiableOn`, not the ambient `fderiv`, which is
the junk value `0` wherever the map is not differentiable in `ℝ^N`. -/
def HasVanishingJacobian {N M : ℕ} {m : Fin N → ℕ}
    (k : (j : Fin N) → Fin (m j) → ℝ)
    (fbar : (Fin M → ℕ) → (Fin N → ℝ) → (Fin N → ℝ)) : Prop :=
  (∀ n, DifferentiableOn ℝ (fbar n) (unitCube N)) ∧
    ∀ x : DiscState N m, ∀ C : Set (Fin N → ℝ),
      C ⊆ regionSet k x → IsCompact C →
      TendstoUniformlyOn (fun n y => fderivWithin ℝ (fbar n) (unitCube N) y)
        (fun _ => (0 : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)))
        (atTop : Filter (Fin M → ℕ)) C

/-- Admissible compact covers: each `K x` is convex and compact with
`K x ⊆ [x]`, and each limit `L x` is an interior point of `K (f x)`
for the topology inherited from the cube. -/
def IsAdmissibleCover {N : ℕ} {m : Fin N → ℕ}
    (k : (j : Fin N) → Fin (m j) → ℝ)
    (f : DiscState N m → DiscState N m)
    (L : DiscState N m → (Fin N → ℝ))
    (K : DiscState N m → Set (Fin N → ℝ)) : Prop :=
  (∀ x, IsCompact (K x) ∧ Convex ℝ (K x) ∧ K x ⊆ regionSet k x) ∧
    ∀ x, IsRelInteriorPoint (unitCube N) (K (f x)) (L x)

/-- Conclusions under (1): for large `n` (eventually in `Filter.atTop` on
`Fin M → ℕ`), each `K x` holds an ODE steady state iff `x` is a fixed point of
`f`, and every steady-state family in `K x` converges to `L x`. -/
def HasSteadyStateCorrespondence {N M : ℕ} {m : Fin N → ℕ}
    (D : Fin N → ℝ)
    (f : DiscState N m → DiscState N m)
    (fbar : (Fin M → ℕ) → (Fin N → ℝ) → (Fin N → ℝ))
    (L : DiscState N m → (Fin N → ℝ))
    (K : DiscState N m → Set (Fin N → ℝ)) : Prop :=
  (∀ᶠ n in (atTop : Filter (Fin M → ℕ)), ∀ x,
    (∃ s ∈ K x, IsSteadyState D (fbar n) s) ↔ f x = x) ∧
    ∀ x, ∀ s : (Fin M → ℕ) → (Fin N → ℝ),
      (∀ᶠ n in (atTop : Filter (Fin M → ℕ)),
        s n ∈ K x ∧ IsSteadyState D (fbar n) (s n)) →
      Tendsto s atTop (𝓝 (L x))

/-- Conclusions under (1) and (2): for large `n`, each `K x` contains at most
one steady state, every steady state in `K x` is asymptotically stable relative
to the cube, and the ODE steady states in `K = ⋃ x, K x` are in one-to-one
correspondence with the fixed points of `f`. Regionwise existence exactly at
fixed points is stated by `HasSteadyStateCorrespondence`. -/
def HasUniqueStableCorrespondence {N M : ℕ} {m : Fin N → ℕ}
    (D : Fin N → ℝ)
    (f : DiscState N m → DiscState N m)
    (fbar : (Fin M → ℕ) → (Fin N → ℝ) → (Fin N → ℝ))
    (K : DiscState N m → Set (Fin N → ℝ)) : Prop :=
  (∀ᶠ n in (atTop : Filter (Fin M → ℕ)), ∀ x, ∀ s₁ s₂ : Fin N → ℝ,
    s₁ ∈ K x → IsSteadyState D (fbar n) s₁ →
    s₂ ∈ K x → IsSteadyState D (fbar n) s₂ → s₁ = s₂) ∧
  (∀ᶠ n in (atTop : Filter (Fin M → ℕ)), ∀ x, ∀ s ∈ K x,
    IsSteadyState D (fbar n) s →
      IsAsymptoticallyStable (odeField D (fbar n)) (unitCube N) s) ∧
  ∀ᶠ n in (atTop : Filter (Fin M → ℕ)),
    Nonempty ({s // s ∈ (⋃ x, K x) ∧ IsSteadyState D (fbar n) s} ≃ {x // f x = x})

/-- Steady states outside `K` lie near the threshold hyperplanes: for every
`δ > 0`, eventually every cube steady state is in `K` or within `δ` of a
threshold hyperplane. -/
def OutsideSteadyStatesNearThresholds {N M : ℕ} {m : Fin N → ℕ}
    (k : (j : Fin N) → Fin (m j) → ℝ)
    (D : Fin N → ℝ)
    (fbar : (Fin M → ℕ) → (Fin N → ℝ) → (Fin N → ℝ))
    (K : DiscState N m → Set (Fin N → ℝ)) : Prop :=
  ∀ δ > 0, ∀ᶠ n in (atTop : Filter (Fin M → ℕ)), ∀ s ∈ unitCube N,
    IsSteadyState D (fbar n) s →
    s ∈ (⋃ x, K x) ∨ ∃ t ∈ thresholdSet k, dist s t < δ

/-- **Steady-state correspondence between sigmoidal ODEs and multistate
networks (Veliz-Cuba et al.).** Let `fbar^n`,
indexed by the vector parameter `n : Fin M → ℕ` of sigmoid exponents, be
continuous maps `[0, 1]^N → [0, 1]^N` and `f` a multistate network on
`S = ∏ j, {0, …, m j}`. Under condition (1) — uniform convergence
`fbar^n → L x ∈ [f x]` on compact subsets of each region `[x]` — then, for `n`
large enough, the ODE `x' = D (fbar^n x - x)` has a steady state in `K x` iff
`x` is a fixed point of `f`, and every such steady-state family tends to `L x`.
Under (1) and (2) — uniform convergence of the within-cube Jacobians to `0` on
compacts — each `K x` holds at most one steady state, every such steady state
is asymptotically stable relative to the cube (for forward solutions staying in
the cube), hence the ODE steady states in `K` are in one-to-one correspondence
with the fixed points of `f`. Moreover, for every `ε > 0` the cover `K` can be
chosen with `μ ([0, 1]^N ∖ K) ≤ ε` with the same conclusions, and for all
`δ > 0` and `n` large enough, every steady state not in `K` is within `δ` of
the threshold hyperplanes.

The one-to-one correspondence is stated under (1) and (2): the source's proof
obtains uniqueness in `K x` only from (2), and it fails under (1) alone.
The maps are indexed by a vector `n` of exponents in `ℕ^M`, with 'n large
enough' and all limits taken as every component of `n` tends to infinity
(`Filter.atTop` on `Fin M → ℕ`); interior points are for the topology
inherited from the cube, as in the source.

Source: A. Veliz-Cuba, J. Arthur, L. Hochstetler, V. Klomps and E. Korpi,
"On the Relationship of Steady States of Continuous and Discrete Models Arising
from Biology", Bulletin of Mathematical Biology 74 (2012), 2779–2792,
doi:10.1007/s11538-012-9778-1; preprint arXiv:1109.5197,
doi:10.48550/arXiv.1109.5197, Theorem 3.4 and Corollary 3.6. -/
theorem_wanted steady_state_correspondence
    {N M : ℕ} {m : Fin N → ℕ}
    (k : (j : Fin N) → Fin (m j) → ℝ)
    (f : DiscState N m → DiscState N m)
    (fbar : (Fin M → ℕ) → (Fin N → ℝ) → (Fin N → ℝ))
    (L : DiscState N m → (Fin N → ℝ))
    (K : DiscState N m → Set (Fin N → ℝ))
    (D : Fin N → ℝ)
    (hk_mem : ∀ j i, 0 < k j i ∧ k j i < 1)
    (hk_mono : ∀ j, StrictMono (k j))
    (hfbar_maps : ∀ n, Set.MapsTo (fbar n) (unitCube N) (unitCube N))
    (hfbar_cont : ∀ n, ContinuousOn (fbar n) (unitCube N))
    (hK : IsAdmissibleCover k f L K)
    (hD : ∀ i, 0 < D i)
    (h1 : HasRegionLimit k f fbar L) :
    HasSteadyStateCorrespondence D f fbar L K ∧
    (HasVanishingJacobian k fbar → HasUniqueStableCorrespondence D f fbar K) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K' : DiscState N m → Set (Fin N → ℝ),
      IsAdmissibleCover k f L K' ∧
      MeasureTheory.volume (unitCube N \ ⋃ x, K' x) ≤ ENNReal.ofReal ε ∧
      HasSteadyStateCorrespondence D f fbar L K' ∧
      (HasVanishingJacobian k fbar → HasUniqueStableCorrespondence D f fbar K') ∧
      OutsideSteadyStatesNearThresholds k D fbar K'

end WantedExt.Biology.SigmoidalMultistateSteadyStateWanted
