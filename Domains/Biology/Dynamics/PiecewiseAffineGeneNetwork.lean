/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Piecewise-affine (Glass) gene network models and their transition maps

A Glass network on `n` genes has concentrations `x ∈ ℝⁿ₊` that evolve as `ẋ = κ(x) - Γ x`, where
`Γ = diag(γ₁, …, γₙ)` holds positive degradation rates and the production rate `κ` is piecewise
constant: it depends on `x` only through step functions `s^±(xᵢ, θᵢ)` at thresholds
`0 = θᵢ⁰ < θᵢ¹ < ⋯ < θᵢ^{qᵢ}` (the extreme values are bounds, not thresholds). The thresholds cut
the state space into rectangular regular domains, indexed by `a ∈ ∏ᵢ {0, …, qᵢ - 1}`; the
regular domain `a` is the box `∏ᵢ (θᵢ^{aᵢ}, θᵢ^{aᵢ+1})`. A function of `x` built from step
functions is the same as a function of the regular domain, so `κ` is given here as a map from
regular domains to production-rate vectors (`GlassNetwork.κ`).

Inside a regular domain `a` the flow is affine, `xⱼ(t) = φⱼ + e^{-γⱼ t}(xⱼ - φⱼ)`
(`GlassNetwork.flow`), converging toward the focal point `φ(a) = Γ⁻¹ κ(a)`
(`GlassNetwork.focal`). As in the source, the focal point of every regular domain is assumed to
lie in a regular domain (not on a threshold), so a trajectory leaves `a` through a facet in one
of its exit directions (`GlassNetwork.exitDirections`), the directions `i` with `φᵢ(a)` outside
`[θᵢ^{aᵢ}, θᵢ^{aᵢ+1}]`. On a wall between two regular domains that the flow crosses in the same
direction from both sides (a transparent wall, `GlassNetwork.IsTransparentWall`), trajectories
are continued by continuity; this is the solution concept of the source across the switching
thresholds. A trajectory entering `a` and leaving it in direction `s` reaches the wall
`x_s = θ` at a point given by the explicit transition map (`GlassNetwork.transitionMap`)

  `xⱼ ↦ φⱼ + (xⱼ - φⱼ) ((φ_s - θ) / (φ_s - x_s))^{γⱼ / γ_s}` for `j ≠ s`,

which is the flow at the exit time (`GlassNetwork.flow_exitTime_eq_transitionMap`).

A periodic sequence of regular domains `a⁰, …, a^{ℓ-1}` with exit directions `s₀, …, s_{ℓ-1}`
(`GlassNetwork.DomainCycle`) gives walls `Wⁱ = aⁱ ∩ aⁱ⁺¹` (`DomainCycle.wall`), local maps
`T⁽ⁱ⁾ : Wⁱ⁻¹ → Wⁱ` and the first-return map `T = T⁽ℓ⁾ ∘ ⋯ ∘ T⁽¹⁾ : W⁰ → W⁰`
(`DomainCycle.returnMap`, indices modulo `ℓ`). Fixed points of `T` are the periodic trajectories
of the network through the sequence.

## References

* Etienne Farcot and Jean-Luc Gouzé, *Limit cycles in piecewise-affine gene network models with
  multiple interaction loops*, International Journal of Systems Science 41 (2010), 119–130;
  preprint arXiv:0903.1969 (2009), Section 2 (equations (1)–(9)) and Section 3.
-/

namespace Domains.Biology.Dynamics.PiecewiseAffineGeneNetwork

open Filter Topology

@[expose] public noncomputable section

/-- **Glass network.** A piecewise-affine gene network model on `n` genes: concentrations
`x ∈ ℝⁿ₊` evolve as `ẋ = κ(x) - Γ x`, where `Γ = diag(γ₁, …, γₙ)` holds positive degradation
rates (`γ`), and `κ` is piecewise constant on the regular domains cut out by the thresholds.

Axis `i` carries the values `0 = θᵢ⁰ < θᵢ¹ < ⋯ < θᵢ^{qᵢ}` (`θ i`), where `θᵢ¹, …, θᵢ^{qᵢ - 1}`
are the thresholds and `0`, `θᵢ^{qᵢ}` bound the concentration. A regular domain is indexed by
`a : (i : Fin n) → Fin (qᵢ)` and is the box `∏ᵢ (θᵢ^{aᵢ}, θᵢ^{aᵢ+1})`; the production rates on it
are `κ a`. The focal point `φ(a) = Γ⁻¹ κ(a)` of every regular domain lies in the closed state
space and on no threshold (the standing assumption `φ(D) ∈ D_r` of the source).

Source: Etienne Farcot and Jean-Luc Gouzé, *Limit cycles in piecewise-affine gene network models
with multiple interaction loops*, International Journal of Systems Science 41 (2010), 119–130;
arXiv:0903.1969, Section 2.1, equations (1)–(4), and Section 2.2.
-/
public structure GlassNetwork (n : ℕ) where
  /-- The number `qᵢ` of regular segments of axis `i`. -/
  q : Fin n → ℕ
  q_pos : ∀ i, 0 < q i
  /-- The values `θᵢ⁰ = 0 < θᵢ¹ < ⋯ < θᵢ^{qᵢ}` on axis `i`. -/
  θ : (i : Fin n) → Fin (q i + 1) → ℝ
  θ_zero : ∀ i, θ i 0 = 0
  θ_strictMono : ∀ i, StrictMono (θ i)
  /-- The degradation rates `γᵢ`. -/
  γ : Fin n → ℝ
  γ_pos : ∀ i, 0 < γ i
  /-- The production rates `κ(a)` on each regular domain `a`. -/
  κ : ((i : Fin n) → Fin (q i)) → Fin n → ℝ
  κ_nonneg : ∀ a i, 0 ≤ κ a i
  focal_le : ∀ a i, κ a i / γ i ≤ θ i (Fin.last (q i))
  focal_ne_threshold : ∀ a i (k : Fin (q i + 1)), k ≠ 0 → k ≠ Fin.last (q i) →
    κ a i / γ i ≠ θ i k

namespace GlassNetwork

variable {n : ℕ} (N : GlassNetwork n)

/-- **Regular domains.** The regular domains of a Glass network are indexed by
`a : (i : Fin n) → Fin (qᵢ)`; `a` stands for the box `∏ᵢ (θᵢ^{aᵢ}, θᵢ^{aᵢ+1})`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 2.1, equation (4). -/
public abbrev Domain := (i : Fin n) → Fin (N.q i)

/-- **Lower threshold.** The lower bound `θᵢ^{aᵢ}` of the regular domain `a` in direction `i`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 2.2 (the function `θᵢ⁻`). -/
public def lower (a : N.Domain) (i : Fin n) : ℝ := N.θ i (a i).castSucc

/-- **Upper threshold.** The upper bound `θᵢ^{aᵢ+1}` of the regular domain `a` in direction `i`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 2.2 (the function `θᵢ⁺`). -/
public def upper (a : N.Domain) (i : Fin n) : ℝ := N.θ i (a i).succ

/-- **Focal point.** The focal point `φ(a) = Γ⁻¹ κ(a)` of the regular domain `a`, the attracting
equilibrium of the affine flow inside `a`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 2.2. -/
public def focal (a : N.Domain) (i : Fin n) : ℝ := N.κ a i / N.γ i

/-- **Regular flow.** Inside the regular domain `a`, the solution of `ẋ = κ(a) - Γ x` from `x` is
`xⱼ(t) = φⱼ(a) + e^{-γⱼ t} (xⱼ - φⱼ(a))`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 2.2, equation (5). -/
public def flow (a : N.Domain) (x : Fin n → ℝ) (t : ℝ) (j : Fin n) : ℝ :=
  N.focal a j + Real.exp (-(N.γ j * t)) * (x j - N.focal a j)

/-- **Exit directions.** The directions `i` in which trajectories leave the regular domain `a`:
those with `φᵢ(a) < θᵢ^{aᵢ}` or `φᵢ(a) > θᵢ^{aᵢ+1}`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 2.2 (the set `I_out(a)`). -/
public def exitDirections (a : N.Domain) : Set (Fin n) :=
  {i | N.focal a i < N.lower a i ∨ N.upper a i < N.focal a i}

/-- **Exit threshold.** The threshold crossed when leaving the regular domain `a` in an exit
direction `i`: the upper bound `θᵢ^{aᵢ+1}` if `φᵢ(a)` lies above it, and the lower bound `θᵢ^{aᵢ}`
otherwise.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 2.2 and Section 3.2 (the value
`θ_{sᵢ}^{(i)}`). -/
public def exitThreshold (a : N.Domain) (i : Fin n) : ℝ :=
  if N.upper a i < N.focal a i then N.upper a i else N.lower a i

/-- **Crossing into the next domain.** The regular domain `b` is the neighbour of `a` across its
facet in the exit direction `s`: `b` agrees with `a` except in direction `s`, where it is the next
segment up if `φ_s(a) > θ_s^{a_s+1}` and the next segment down if `φ_s(a) < θ_s^{a_s}`; that is,
`b - a = ε e_s` with `ε` the sign of the exit.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 3.2 (`a^{i+1} - aⁱ = εᵢ e_{sᵢ}`). -/
public def CrossesInto (a b : N.Domain) (s : Fin n) : Prop :=
  (∀ j, j ≠ s → b j = a j) ∧
    ((N.upper a s < N.focal a s ∧ (b s : ℕ) = a s + 1) ∨
      (N.focal a s < N.lower a s ∧ (b s : ℕ) + 1 = a s))

/-- **Transparent wall.** The wall between the regular domain `a` and its neighbour `b` across the
exit direction `s` is transparent when the flow in `b` crosses it in the same direction as the
flow in `a`: with `θ` the threshold between them, `φ_s(a)` and `φ_s(b)` lie on the same side of
`θ`, beyond it in the direction of the exit. Trajectories through a transparent wall are
continued by continuity.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 2.2 (black, white and transparent walls). -/
public def IsTransparentWall (a b : N.Domain) (s : Fin n) : Prop :=
  (N.upper a s < N.focal a s ∧ N.upper a s < N.focal b s) ∨
    (N.focal a s < N.lower a s ∧ N.focal b s < N.lower a s)

/-- **Exit wall.** The closed facet of the regular domain `a` through which trajectories leave it
in the exit direction `s`: the points with `x_s` equal to the exit threshold and
`θⱼ^{aⱼ} ≤ xⱼ ≤ θⱼ^{aⱼ+1}` for `j ≠ s`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 3.2 (walls `Wⁱ = aⁱ ∩ aⁱ⁺¹`, taken closed). -/
public def wall (a : N.Domain) (s : Fin n) : Set (Fin n → ℝ) :=
  {x | x s = N.exitThreshold a s ∧ ∀ j, j ≠ s → x j ∈ Set.Icc (N.lower a j) (N.upper a j)}

/-- **Transition map.** The map sending a point `x` on the entry wall of the regular domain `a`
to the point where its trajectory leaves `a` through the facet in the exit direction `s`: with
`φ = φ(a)` and `θ` the exit threshold, coordinate `s` becomes `θ` and, for `j ≠ s`,
`xⱼ ↦ φⱼ + (xⱼ - φⱼ) ((φ_s - θ) / (φ_s - x_s))^{γⱼ / γ_s}`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 2.2, equation (7), and Section 3.2,
equation (9). -/
public def transitionMap (a : N.Domain) (s : Fin n) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j = s then N.exitThreshold a s
  else N.focal a j + (x j - N.focal a j) *
    ((N.focal a s - N.exitThreshold a s) / (N.focal a s - x s)) ^ (N.γ j / N.γ s)

/-- **Exit time.** The time a trajectory from `x` takes to reach the exit threshold of the regular
domain `a` in direction `s`: `τ = (1/γ_s) ln((φ_s - x_s) / (φ_s - θ))`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 2.2, equation (6). -/
public def exitTime (a : N.Domain) (s : Fin n) (x : Fin n → ℝ) : ℝ :=
  Real.log ((N.focal a s - x s) / (N.focal a s - N.exitThreshold a s)) / N.γ s

/-- **The transition map is the flow at the exit time.** If `(φ_s - θ) / (φ_s - x_s) > 0`, where
`θ` is the exit threshold of the regular domain `a` in direction `s`, then following the affine
flow of `a` from `x` for the exit time reaches the exit wall at the image of `x` under the
transition map. -/
public theorem flow_exitTime_eq_transitionMap (a : N.Domain) (s : Fin n) (x : Fin n → ℝ)
    (hpos : 0 < (N.focal a s - N.exitThreshold a s) / (N.focal a s - x s)) :
    N.flow a x (N.exitTime a s x) = N.transitionMap a s x := by
  set r := (N.focal a s - N.exitThreshold a s) / (N.focal a s - x s) with hr
  have hx : N.focal a s - x s ≠ 0 := by
    intro h
    rw [hr, h, div_zero] at hpos
    exact lt_irrefl _ hpos
  have hγs := (N.γ_pos s).ne'
  have hlog : Real.log ((N.focal a s - x s) / (N.focal a s - N.exitThreshold a s)) =
      -Real.log r := by
    rw [hr, ← Real.log_inv, inv_div]
  funext j
  unfold flow transitionMap exitTime
  rw [hlog]
  by_cases hj : j = s
  · subst hj
    simp only [↓reduceIte]
    have hexp : Real.exp (-(N.γ j * (-Real.log r / N.γ j))) = r := by
      rw [show -(N.γ j * (-Real.log r / N.γ j)) = Real.log r by field_simp]
      exact Real.exp_log hpos
    rw [hexp, hr]
    field_simp
    ring
  · simp only [hj, ↓reduceIte]
    have hexp : Real.exp (-(N.γ j * (-Real.log r / N.γ s))) = r ^ (N.γ j / N.γ s) := by
      rw [Real.rpow_def_of_pos hpos]
      congr 1
      field_simp
    rw [hexp]
    ring

/-- **Periodic sequence of regular domains.** A sequence `a⁰, …, a^{ℓ-1}` of regular domains with
exit directions `s₀, …, s_{ℓ-1}`, indexed cyclically by `Fin ℓ` (so `a^ℓ = a⁰`). The hypotheses
that the flow visits the domains in this order are stated separately.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 3.2 (the sequence `C`). -/
public structure DomainCycle (ℓ : ℕ) where
  /-- The regular domains `aⁱ`. -/
  a : Fin ℓ → N.Domain
  /-- The exit direction `sᵢ` of `aⁱ`. -/
  s : Fin ℓ → Fin n

namespace DomainCycle

variable {N} {ℓ : ℕ} [NeZero ℓ] (C : N.DomainCycle ℓ)

/-- **Crossed threshold.** The threshold value `θ^{(i)}` crossed when the flow leaves `aⁱ`, so that
the wall `Wⁱ` lies in the hyperplane `x_{sᵢ} = θ^{(i)}`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 3.2. -/
public def threshold (i : Fin ℓ) : ℝ := N.exitThreshold (C.a i) (C.s i)

/-- **Walls of the sequence.** The closed wall `Wⁱ = aⁱ ∩ aⁱ⁺¹` through which the flow leaves `aⁱ`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 3.2. -/
public def wall (i : Fin ℓ) : Set (Fin n → ℝ) := N.wall (C.a i) (C.s i)

/-- **Local transition maps.** The map `T⁽ⁱ⁾ : Wⁱ⁻¹ → Wⁱ` through the regular domain `aⁱ`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 3.2, equations (8) and (9). -/
public def localMap (i : Fin ℓ) : (Fin n → ℝ) → (Fin n → ℝ) := N.transitionMap (C.a i) (C.s i)

/-- The composite `T⁽ᵏ⁾ ∘ ⋯ ∘ T⁽¹⁾` of the first `k` local transition maps (indices modulo `ℓ`). -/
public def partialMap : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0 => id
  | k + 1 => C.localMap (Fin.ofNat ℓ (k + 1)) ∘ partialMap k

/-- **First-return map.** The map `T = T⁽ℓ⁾ ∘ T⁽ℓ⁻¹⁾ ∘ ⋯ ∘ T⁽¹⁾ : W⁰ → W⁰`, where `T⁽ℓ⁾ = T⁽⁰⁾`.
Its fixed points are the periodic trajectories of the network through the sequence.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 3.2, equation (8). -/
public def returnMap : (Fin n → ℝ) → (Fin n → ℝ) := C.partialMap ℓ

/-- **Zones of the entry wall.** For a sign vector `σ`, the zone `Z₀(σ)` of points `x ∈ W⁰` with
`sign(φⱼ(a⁰) - xⱼ) = σⱼ` for every `j ≠ s₀`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 3.2 (the zones `Zᵢ(σ)`). -/
public def zone (σ : Fin n → SignType) : Set (Fin n → ℝ) :=
  {x | x ∈ C.wall 0 ∧ ∀ j, j ≠ C.s 0 → SignType.sign (N.focal (C.a 0) j - x j) = σ j}

/-- **Interior of a zone.** The interior of `Z₀(σ)` relative to the hyperplane of `W⁰`: the points
with `x_{s₀} = θ^{(0)}` and, for `j ≠ s₀`, `θⱼ^{a⁰ⱼ} < xⱼ < θⱼ^{a⁰ⱼ+1}` and
`sign(φⱼ(a⁰) - xⱼ) = σⱼ`.

Source: Farcot and Gouzé, arXiv:0903.1969, Theorem 2 (`int Z₀(σ⁰)`). -/
public def zoneInterior (σ : Fin n → SignType) : Set (Fin n → ℝ) :=
  {x | x (C.s 0) = C.threshold 0 ∧ ∀ j, j ≠ C.s 0 →
    N.lower (C.a 0) j < x j ∧ x j < N.upper (C.a 0) j ∧
      SignType.sign (N.focal (C.a 0) j - x j) = σ j}

/-- **Two distinct thresholds crossed in one direction.** Some direction is crossed along the
sequence at two distinct threshold values.

Source: Farcot and Gouzé, arXiv:0903.1969, Proposition 2. -/
public def TwoThresholdsCrossed : Prop :=
  ∃ i k, C.s i = C.s k ∧ C.threshold i ≠ C.threshold k

/-- **The common point of the walls.** The point whose `j`-th coordinate is the threshold value
`θ^{(i)}` of some `i` with `sᵢ = j` (and `0` if direction `j` is never crossed). When every
direction is crossed at a single threshold value, its coordinates are the crossed thresholds; the
source notes that `⋂ᵢ Wⁱ` is then this single point, a fixed point of the return map, and calls it
`0`.

Source: Farcot and Gouzé, arXiv:0903.1969, Section 3.3 (before Theorem 2). -/
public def commonPoint (j : Fin n) : ℝ :=
  if h : ∃ i, C.s i = j then C.threshold h.choose else 0

/-- **The corner of a zone.** The corner of `W⁰` all of whose coordinates are threshold values and
which lies in the zone `Z₀(σ)`: coordinate `s₀` is `θ^{(0)}`, and coordinate `j ≠ s₀` is the lower
bound `θⱼ^{a⁰ⱼ}` if `σⱼ = 1` and the upper bound `θⱼ^{a⁰ⱼ+1}` otherwise (the point `0` of the
source when two distinct thresholds are crossed in one direction).

Source: Farcot and Gouzé, arXiv:0903.1969, Section 3.3 (before Theorem 2). -/
public def corner (σ : Fin n → SignType) (j : Fin n) : ℝ :=
  if j = C.s 0 then C.threshold 0
  else if σ j = 1 then N.lower (C.a 0) j else N.upper (C.a 0) j

/-- **Jacobian of the return map on the entry wall.** The matrix of partial derivatives
`∂Tₖ/∂xⱼ` of the return map at `x` for `j, k ≠ s₀`, that is, the Jacobian of `T` on the
hyperplane of `W⁰` (the coordinates other than `s₀`).

Source: Farcot and Gouzé, arXiv:0903.1969, Section 3.3 (`DT(0)`). -/
public def wallJacobian (x : Fin n → ℝ) :
    Matrix {j : Fin n // j ≠ C.s 0} {j : Fin n // j ≠ C.s 0} ℝ :=
  (MetaMathlibExt.jacobianMatrix C.returnMap x).submatrix Subtype.val Subtype.val

/-- **Unique attracting fixed point away from `o`.** The return map has a unique fixed point
`q ∈ W⁰ \ {o}`; it lies in the interior of the zone `Z₀(σ)`, and `Tᵏ x → q` for every
`x ∈ W⁰ \ {o}`. The source reads a fixed point of `T` as a periodic trajectory of the network
through the sequence (Section 2.2).

Source: Farcot and Gouzé, arXiv:0903.1969, Theorem 2 (ii). -/
public def HasUniqueAttractingFixedPoint (σ : Fin n → SignType) (o : Fin n → ℝ) : Prop :=
  ∃ q ∈ C.zoneInterior σ, q ≠ o ∧ C.returnMap q = q ∧
    (∀ q' ∈ C.wall 0, q' ≠ o → C.returnMap q' = q' → q' = q) ∧
    ∀ x ∈ C.wall 0, x ≠ o → Tendsto (fun k => C.returnMap^[k] x) atTop (𝓝 q)

end DomainCycle

end GlassNetwork

end

end Domains.Biology.Dynamics.PiecewiseAffineGeneNetwork
