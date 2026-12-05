/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stability of a fixed point of a map

For a map `f : X → X` of a pseudometric space and a set `S` of admissible initial states (the
state space of a model, such as a nonnegative orthant), this file fixes the discrete-time
stability notions of a point `x` relative to `S`:

* `IsLyapunovStableOn f S x`: for every `ε > 0` there is `δ > 0` such that every `y ∈ S` with
  `dist y x < δ` has `dist (f^[n] y) x < ε` for all `n`. The point is *unstable* when this fails.
* `IsLocallyAttractingOn f S x`: there is `δ > 0` such that `f^[n] y → x` for every `y ∈ S` with
  `dist y x < δ`.
* `IsLocallyAsymptoticallyStableOn f S x`: both.

For a fixed point `x` of a continuous map of a metric space and `S` the whole space, these are
the notions stable, attracting and asymptotically stable (stable and attracting) of Teschl's
§10.2. Here `X` is any pseudometric space, `f` any map and `x` any point, and only initial
states in `S` count; the orbits themselves may leave `S`.

## Main results

* `IsLyapunovStableOn.mono`, `IsLocallyAttractingOn.mono`, `IsLocallyAsymptoticallyStableOn.mono`:
  each notion passes to a smaller set of initial states.
* `IsLyapunovStableOn.isFixedPt`: in a metric space, a Lyapunov stable point that lies in `S` is a
  fixed point.
* `not_isLyapunovStableOn_of_escape`: orbits starting in `S` arbitrarily close to `x` that leave
  a fixed ball around `x` make `x` unstable.
* `isLocallyAsymptoticallyStableOn_of_dist_le_mul`: a map that sends `S` into itself and moves
  every point of `S` near `x` closer to `x` by a factor `k < 1` makes `x` locally asymptotically
  stable relative to `S`.
* `isLocallyAsymptoticallyStableOn_of_hasDerivAt`: a fixed point `c` of a real function `g` with
  `|g'(c)| < 1` is locally asymptotically stable relative to every set that `g` maps into itself.

Related notions: equilibria of differential equations in
`MathlibExt.Analysis.ODE.LocalExponentialStability` and `MathlibExt.Dynamics.EquilibriumStability`,
solutions of delay difference equations, with a whole initial history, in
`MathlibExt.Dynamics.DelayedDifferenceEquation`, and the rate of convergence of the iteration of a
twice continuously differentiable real function at a fixed point with `|g'| < 1` in
`MathlibExt.Analysis.Numerical.LocalFixedPointIteration.local_fixedPoint_iteration`.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, American Mathematical
  Society, read in the author's preliminary version (preface dated April 2012), numbering as
  there: §6.5, p. 198 ("unstable"), and §10.2, pp. 282–284, with Theorem 10.1.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace MathlibExt.Dynamics.FixedPointStability

variable {X : Type*}

section PseudoMetric

variable [PseudoMetricSpace X]

/-- **Lyapunov stability of a point of a map, relative to a set.** For every `ε > 0` there is
`δ > 0` such that every `y ∈ S` with `dist y x < δ` satisfies `dist (f^[n] y) x < ε` for every
`n : ℕ`. A point is *unstable* (relative to `S`) when this fails.

Teschl's version: a fixed point `p` of a continuous map `f` of a metric space `M` is stable when
every neighborhood `U` of `p` contains a neighborhood `V` of `p` with `f^m(V) ⊆ U` for every `m`,
and unstable otherwise; for such `p` and `S = M` this is the condition here.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, American Mathematical
Society, read in the author's preliminary version (preface dated April 2012), numbering as there:
§10.2, p. 284, and, for "unstable", §6.5, p. 198, whose definitions §10.2 adopts. -/
def IsLyapunovStableOn (f : X → X) (S : Set X) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ S, dist y x < δ → ∀ n : ℕ, dist (f^[n] y) x < ε

/-- **Local attraction to a point of a map, relative to a set.** There is `δ > 0` such that the
orbit `f^[n] y` tends to `x` as `n → ∞` for every `y ∈ S` with `dist y x < δ`.

Teschl's version: a fixed point `p` of a continuous map `f` of a metric space `M` is attracting
when some open neighborhood of `p` lies in its stable set `{y | f^n(y) → p}`; for such `p` and
`S = M` this is the condition here.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, American Mathematical
Society, read in the author's preliminary version (preface dated April 2012), numbering as there:
§10.2, p. 283. -/
def IsLocallyAttractingOn (f : X → X) (S : Set X) (x : X) : Prop :=
  ∃ δ > 0, ∀ y ∈ S, dist y x < δ → Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 x)

/-- **Local asymptotic stability of a point of a map, relative to a set.** The point `x` is
Lyapunov stable and locally attracting for `f`, both relative to `S`.

Teschl's version: a fixed point of a continuous map of a metric space is asymptotically stable
when it is stable and attracting; for `S` the whole space this is the condition here.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, American Mathematical
Society, read in the author's preliminary version (preface dated April 2012), numbering as there:
§10.2, p. 284. -/
def IsLocallyAsymptoticallyStableOn (f : X → X) (S : Set X) (x : X) : Prop :=
  IsLyapunovStableOn f S x ∧ IsLocallyAttractingOn f S x

/-- **Asymptotic stability implies Lyapunov stability.** A point that is locally asymptotically
stable for `f` relative to `S` is Lyapunov stable for `f` relative to `S`.

Source: derived here, immediate from the definition. -/
theorem IsLocallyAsymptoticallyStableOn.isLyapunovStableOn {f : X → X} {S : Set X} {x : X}
    (h : IsLocallyAsymptoticallyStableOn f S x) : IsLyapunovStableOn f S x :=
  h.1

/-- **Lyapunov stability for fewer initial states.** If `x` is Lyapunov stable for `f` relative to
`S` and `T ⊆ S`, then `x` is Lyapunov stable for `f` relative to `T`.

Source: derived here, immediate from the definition. -/
theorem IsLyapunovStableOn.mono {f : X → X} {S T : Set X} {x : X} (h : IsLyapunovStableOn f S x)
    (hT : T ⊆ S) : IsLyapunovStableOn f T x := fun ε hε => by
  obtain ⟨δ, hδ, hstab⟩ := h ε hε
  exact ⟨δ, hδ, fun y hy => hstab y (hT hy)⟩

/-- **Local attraction for fewer initial states.** If `x` is locally attracting for `f` relative
to `S` and `T ⊆ S`, then `x` is locally attracting for `f` relative to `T`.

Source: derived here, immediate from the definition. -/
theorem IsLocallyAttractingOn.mono {f : X → X} {S T : Set X} {x : X}
    (h : IsLocallyAttractingOn f S x) (hT : T ⊆ S) : IsLocallyAttractingOn f T x := by
  obtain ⟨δ, hδ, hattr⟩ := h
  exact ⟨δ, hδ, fun y hy => hattr y (hT hy)⟩

/-- **Local asymptotic stability for fewer initial states.** If `x` is locally asymptotically
stable for `f` relative to `S` and `T ⊆ S`, then `x` is locally asymptotically stable for `f`
relative to `T`.

Source: derived here, immediate from the definition. -/
theorem IsLocallyAsymptoticallyStableOn.mono {f : X → X} {S T : Set X} {x : X}
    (h : IsLocallyAsymptoticallyStableOn f S x) (hT : T ⊆ S) :
    IsLocallyAsymptoticallyStableOn f T x :=
  ⟨h.1.mono hT, h.2.mono hT⟩

/-- **Escaping orbits make a point unstable.** Let `ε > 0`. If for every `δ > 0` some `y ∈ S`
with `dist y x < δ` has an iterate `f^[n] y` with `ε ≤ dist (f^[n] y) x`, then `x` is not
Lyapunov stable for `f` relative to `S`.

Source: derived here, by negating `IsLyapunovStableOn`. -/
theorem not_isLyapunovStableOn_of_escape {f : X → X} {S : Set X} {x : X} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ δ > 0, ∃ y ∈ S, dist y x < δ ∧ ∃ n : ℕ, ε ≤ dist (f^[n] y) x) :
    ¬ IsLyapunovStableOn f S x := by
  intro hs
  obtain ⟨δ, hδ, hstab⟩ := hs ε hε
  obtain ⟨y, hyS, hy, n, hn⟩ := h δ hδ
  exact absurd (hstab y hyS hy n) (not_lt.2 hn)

private theorem iterate_contraction {f : X → X} {S : Set X} {x : X} {k η : ℝ} (hk0 : 0 ≤ k)
    (hk : k < 1) (hS : MapsTo f S S) (h : ∀ y ∈ S, dist y x < η → dist (f y) x ≤ k * dist y x)
    {y : X} (hyS : y ∈ S) (hy : dist y x < η) :
    ∀ n : ℕ, f^[n] y ∈ S ∧ dist (f^[n] y) x ≤ k ^ n * dist y x := by
  intro n
  induction n with
  | zero => simp [hyS]
  | succ n ih =>
    obtain ⟨hnS, hnd⟩ := ih
    have hpow : k ^ n ≤ 1 := pow_le_one₀ hk0 hk.le
    have hlt : dist (f^[n] y) x < η :=
      lt_of_le_of_lt (hnd.trans (mul_le_of_le_one_left dist_nonneg hpow)) hy
    rw [iterate_succ_apply']
    refine ⟨hS hnS, (h _ hnS hlt).trans ?_⟩
    calc k * dist (f^[n] y) x ≤ k * (k ^ n * dist y x) := mul_le_mul_of_nonneg_left hnd hk0
      _ = k ^ (n + 1) * dist y x := by ring

/-- **A local contraction towards a point gives local asymptotic stability.** Let `f` map `S`
into itself, and let `0 ≤ k < 1` and `η > 0` be such that `dist (f y) x ≤ k * dist y x` for every
`y ∈ S` with `dist y x < η`. Then `x` is locally asymptotically stable for `f` relative to `S`.

Source: derived here; the proof of Theorem 10.1 of G. Teschl, *Ordinary Differential Equations
and Dynamical Systems*, American Mathematical Society, read in the author's preliminary version
(preface dated April 2012), numbering as there, uses the same contraction to show attraction. -/
theorem isLocallyAsymptoticallyStableOn_of_dist_le_mul {f : X → X} {S : Set X} {x : X}
    {k η : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hη : 0 < η) (hS : MapsTo f S S)
    (h : ∀ y ∈ S, dist y x < η → dist (f y) x ≤ k * dist y x) :
    IsLocallyAsymptoticallyStableOn f S x := by
  refine ⟨fun ε hε => ⟨min η ε, lt_min hη hε, fun y hyS hy n => ?_⟩,
    ⟨η, hη, fun y hyS hy => ?_⟩⟩
  · have hyη : dist y x < η := lt_of_lt_of_le hy (min_le_left _ _)
    have hyε : dist y x < ε := lt_of_lt_of_le hy (min_le_right _ _)
    have hn := (iterate_contraction hk0 hk hS h hyS hyη n).2
    have hpow : k ^ n ≤ 1 := pow_le_one₀ hk0 hk.le
    exact lt_of_le_of_lt (hn.trans (mul_le_of_le_one_left dist_nonneg hpow)) hyε
  · rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => k ^ n * dist y x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk).mul_const (dist y x)
    exact squeeze_zero (fun n => dist_nonneg)
      (fun n => (iterate_contraction hk0 hk hS h hyS hy n).2) hlim

end PseudoMetric

/-- **A Lyapunov stable point of `S` is a fixed point.** Let `X` be a metric space. If `x ∈ S` is
Lyapunov stable for `f` relative to `S`, then `f x = x`.

Source: derived here, from the orbit of `x` itself at `n = 1`. -/
theorem IsLyapunovStableOn.isFixedPt [MetricSpace X] {f : X → X} {S : Set X} {x : X}
    (h : IsLyapunovStableOn f S x) (hx : x ∈ S) : IsFixedPt f x := by
  by_contra hne
  obtain ⟨δ, hδ, hstab⟩ := h (dist (f x) x) (dist_pos.2 hne)
  have := hstab x hx (by simpa using hδ) 1
  simp at this

/-- **Derivative test for a fixed point of a real function.** Let `g : ℝ → ℝ` map `S` into
itself, fix `c` and have derivative `g'` at `c` with `|g'| < 1`. Then `c` is locally
asymptotically stable for `g` relative to `S`.

Teschl's version: if `f ∈ C¹(U, U)` with `U ⊆ ℝⁿ` and every eigenvalue of the derivative of `f` at
a fixed point `p` lies inside the unit circle, then `p` is attracting; his proof bounds
`|f(x) - p| ≤ θ |x - p|`, `θ < 1`, on a ball around `p`.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, American Mathematical
Society, read in the author's preliminary version (preface dated April 2012), numbering as there:
§10.2, Theorem 10.1. Here the map is real, `g` is differentiable only at `c`, the initial states
are those of `S`, and the contraction `|g y - c| ≤ ((1 + |g'|)/2) |y - c|` near `c` gives
Lyapunov stability as well as attraction. -/
theorem isLocallyAsymptoticallyStableOn_of_hasDerivAt {g : ℝ → ℝ} {S : Set ℝ} {c g' : ℝ}
    (hg : HasDerivAt g g' c) (hc : g c = c) (hg' : |g'| < 1) (hS : MapsTo g S S) :
    IsLocallyAsymptoticallyStableOn g S c := by
  have hε : 0 < (1 - |g'|) / 2 := by linarith
  have hlo := (hasDerivAt_iff_isLittleO.1 hg).def hε
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hlo
  refine isLocallyAsymptoticallyStableOn_of_dist_le_mul (k := (1 + |g'|) / 2) (η := η)
    (by positivity) (by linarith) hη hS fun y _ hy => ?_
  have hy' := hball hy
  rw [hc, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hy'
  rw [Real.dist_eq, Real.dist_eq]
  have habs : |(y - c) * g'| = |y - c| * |g'| := abs_mul _ _
  calc |g y - c| = |(g y - c - (y - c) * g') + (y - c) * g'| := by ring_nf
    _ ≤ |g y - c - (y - c) * g'| + |(y - c) * g'| := abs_add_le _ _
    _ ≤ (1 - |g'|) / 2 * |y - c| + |y - c| * |g'| := by rw [habs]; linarith
    _ = (1 + |g'|) / 2 * |y - c| := by ring

end MathlibExt.Dynamics.FixedPointStability
