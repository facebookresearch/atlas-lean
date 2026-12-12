/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Equilibria, Hopf threshold and fear-driven extinction in a herd predator–prey model (wanted)

Prey density `u` and predator density `v` satisfy

  `u' = a u / (1 + k v) - b u ^ 2 - c u ^ p v ^ m`,   `v' = -d v + e u ^ p v ^ m`,

with `a, b, c, d, e > 0`, fear level `k ≥ 0`, prey herd exponent `0 < p < 1` and predator
mutual-interference exponent `0 < m < 1` (`Params`, `preyRate`, `predatorRate`, `IsSolution`).

* `IsCoexistenceEquilibrium`, `jacobian`: a state of positive densities at which both rates
  vanish, and the Jacobian matrix of the model there, written with the two nullcline relations
  substituted.
* `IsLocallyAsymptoticallyStable`: Lyapunov stability together with the convergence of every
  solution that starts close enough.
* `hopfThreshold`: the fear level `kₕ` of the source, the level at which the trace of the
  Jacobian matrix at a coexistence equilibrium vanishes.
* `equilibria_hopf_and_fear_extinction`: what the page states — how many coexistence equilibria
  there are and when they are stable, boundedness and dissipativity, the saddle-node and Hopf
  bifurcations in the fear level, and the finite-time extinction of the prey that raising the
  fear level can cause.

The herd exponent `p < 1` makes `u ↦ c u ^ p v ^ m` non-Lipschitz at `u = 0`, which is what
allows the prey to reach `0` in finite time. Solutions are taken on `[0, ∞)`, as the source's
trajectories are, and nonnegativity is part of `IsSolution` rather than a claim; boundedness and
dissipativity (the source's Lemma 3.2) are stated, and so is the saddle-node bifurcation of the
source's Theorem 4.1.

## References

* K. Antwi-Fordjour, R. D. Parshad, H. E. Thompson and S. B. Westaway, *Fear-driven extinction
  and (de)stabilization in a predator-prey model incorporating prey herd behavior and mutual
  interference*, AIMS Mathematics 8 (2023), 3353–3377,
  <https://doi.org/10.3934/math.2023173>; read in the preprint arXiv:2108.00546, model (2) of
  Section 2, Theorems 3.3, 4.1, 4.2 and 5.1.
* L. Perko, *Differential Equations and Dynamical Systems*, 2nd ed., Springer (1996), Chapter 4,
  Section 4.4 (the Hopf bifurcation) and Theorem 1, p. 330 (Sotomayor's theorem).
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.Ecology.HerdFearPredatorPreyWanted

open Filter Matrix
open scoped Topology

/-- **The parameters of the herd predator–prey model with fear**: the prey birth rate `a`, the
prey self-limitation `b`, the predation rate `c`, the predator death rate `d` and conversion rate
`e`, all positive, the prey herd behaviour exponent `p` and the predator mutual-interference
exponent `m`, both in `(0, 1)`. The fear level `k ≥ 0` is not part of the parameters: it is the
bifurcation parameter. -/
structure Params where
  /-- The prey birth rate. -/
  a : ℝ
  /-- The prey self-limitation rate. -/
  b : ℝ
  /-- The predation rate. -/
  c : ℝ
  /-- The predator death rate. -/
  d : ℝ
  /-- The conversion rate of predation into predator births. -/
  e : ℝ
  /-- The prey herd behaviour exponent: only the herd boundary is exposed to predation. -/
  p : ℝ
  /-- The predator mutual-interference exponent. -/
  m : ℝ
  /-- The prey birth rate is positive. -/
  a_pos : 0 < a
  /-- The prey self-limitation rate is positive. -/
  b_pos : 0 < b
  /-- The predation rate is positive. -/
  c_pos : 0 < c
  /-- The predator death rate is positive. -/
  d_pos : 0 < d
  /-- The conversion rate is positive. -/
  e_pos : 0 < e
  /-- The herd exponent is positive. -/
  p_pos : 0 < p
  /-- The herd exponent is below one, so that the predation term is not Lipschitz at `u = 0`. -/
  p_lt_one : p < 1
  /-- The mutual-interference exponent is positive. -/
  m_pos : 0 < m
  /-- The mutual-interference exponent is below one. -/
  m_lt_one : m < 1

namespace Params

variable (P : Params)

/-- **The prey growth rate** `a u / (1 + k v) - b u ^ 2 - c u ^ p v ^ m` at fear level `k`:
logistic growth whose birth term is divided by `1 + k v`, less the predation `c u ^ p v ^ m`. -/
noncomputable def preyRate (k u v : ℝ) : ℝ :=
  P.a * u / (1 + k * v) - P.b * u ^ 2 - P.c * u ^ P.p * v ^ P.m

/-- **The predator growth rate** `-d v + e u ^ p v ^ m`: death at rate `d` and births from the
predation term, with the same herd and mutual-interference exponents. -/
noncomputable def predatorRate (u v : ℝ) : ℝ :=
  -P.d * v + P.e * u ^ P.p * v ^ P.m

/-- **The vector field of the model** at fear level `k`, as a map of `Fin 2 → ℝ`: the prey rate
in coordinate `0` and the predator rate in coordinate `1`. -/
noncomputable def field (k : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![P.preyRate k (x 0) (x 1), P.predatorRate (x 0) (x 1)]

/-- **A solution of the model** at fear level `k`: two functions of time that are nonnegative on
`[0, ∞)` and satisfy the two rate equations there. Nonnegativity is part of this definition, not
a claim about the equations. -/
def IsSolution (k : ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    0 ≤ u t ∧ 0 ≤ v t ∧
      HasDerivAt u (P.preyRate k (u t) (v t)) t ∧ HasDerivAt v (P.predatorRate (u t) (v t)) t

/-- **A coexistence equilibrium** at fear level `k`: positive prey and predator densities at
which both rates vanish, that is, a point of the open quadrant where the prey nullcline
`a / (1 + k v) = b u + c u ^ (p - 1) v ^ m` and the predator nullcline `e u ^ p v ^ (m - 1) = d`
meet. -/
def IsCoexistenceEquilibrium (k u v : ℝ) : Prop :=
  0 < u ∧ 0 < v ∧ P.preyRate k u v = 0 ∧ P.predatorRate u v = 0

/-- **The Jacobian matrix of the model at a coexistence equilibrium** `(u, v)` at fear level `k`,
with the two nullcline relations substituted:

  `J = !![-b u + c (1 - p) u ^ (p - 1) v ^ m, -a k u / (1 + k v) ^ 2 - c m u ^ p v ^ (m - 1);
          e p u ^ (p - 1) v ^ m, -d (1 - m)]`.

Away from a coexistence equilibrium the entries are not the partial derivatives of the rates. -/
noncomputable def jacobian (k u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-P.b * u + P.c * (1 - P.p) * u ^ (P.p - 1) * v ^ P.m,
      -(P.a * k * u / (1 + k * v) ^ 2) - P.c * P.m * u ^ P.p * v ^ (P.m - 1);
    P.e * P.p * u ^ (P.p - 1) * v ^ P.m, -P.d * (1 - P.m)]

/-- **Lyapunov stability of a state** `(ustar, vstar)` at fear level `k`: every solution that
starts close enough to it stays as close to it as one asks. -/
def IsLyapunovStable (k ustar vstar : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ u v : ℝ → ℝ, P.IsSolution k u v →
    dist (u 0, v 0) (ustar, vstar) < δ → ∀ t ≥ (0 : ℝ), dist (u t, v t) (ustar, vstar) < ε

/-- **Local asymptotic stability of a state** `(ustar, vstar)` at fear level `k`: Lyapunov
stability together with the convergence to it of every solution that starts close enough. -/
def IsLocallyAsymptoticallyStable (k ustar vstar : ℝ) : Prop :=
  P.IsLyapunovStable k ustar vstar ∧
    ∃ δ > 0, ∀ u v : ℝ → ℝ, P.IsSolution k u v → dist (u 0, v 0) (ustar, vstar) < δ →
      Tendsto (fun t => (u t, v t)) atTop (𝓝 (ustar, vstar))

/-- **The Hopf threshold** at a coexistence equilibrium `(u, v)`:

  `kₕ = (a / (2 b u + c p u ^ (p - 1) v ^ m + d (1 - m)) - 1) / v`,

the fear level at which the trace of the Jacobian matrix at that equilibrium vanishes. -/
noncomputable def hopfThreshold (u v : ℝ) : ℝ :=
  (P.a / (2 * P.b * u + P.c * P.p * u ^ (P.p - 1) * v ^ P.m + P.d * (1 - P.m)) - 1) / v

end Params

open Params

/-- **Equilibria, Hopf threshold and fear-driven finite-time extinction in a herd predator–prey
model.** For the model `u' = a u / (1 + k v) - b u ^ 2 - c u ^ p v ^ m`, `v' = -d v + e u ^ p v ^ m`
with positive `a, b, c, d, e`, fear level `k ≥ 0` and exponents `p, m ∈ (0, 1)`:

1. **Coexistence equilibria.** If `p + m > 1` there is exactly one coexistence equilibrium. If
   `p + m = 1` there is one if and only if `a > c (e / d) ^ (m / (1 - m))`, and then exactly one.
   If `p + m < 1` there are at most two; a lone one is a tangency of the two nullclines, its
   Jacobian matrix having determinant `0`; and when there are two, `(u₁, v₁)` and `(u₂, v₂)` with
   `u₁ < u₂`, then `u₂ < a / b` and `(u₁, v₁)` is a saddle, its Jacobian matrix having negative
   determinant.
2. **Routh–Hurwitz.** A coexistence equilibrium whose Jacobian matrix has negative trace and
   positive determinant is locally asymptotically stable, and one whose Jacobian matrix has
   positive trace, or negative determinant, is unstable: not even Lyapunov stable. These
   conditions are sufficient, not necessary: at trace `0` with positive determinant the
   equilibrium can still attract.
3. **Hopf bifurcation in the fear level.** Let `k ↦ (u k, v k)` be a branch of coexistence
   equilibria near a fear level `kₕ = hopfThreshold (u kₕ) (v kₕ)`, continuous at `kₕ`, at which
   the trace of the Jacobian matrix vanishes, its determinant is positive, and the trace has a
   nonzero derivative in `k` (the transversality condition, the trace being twice the real part
   of each eigenvalue there). Then for every `ε > 0` there are a fear level `k` with
   `|k - kₕ| < ε` and a nonconstant periodic solution of the model at that fear level, defined
   for all times and staying within `ε` of `(u kₕ, v kₕ)`.
4. **Boundedness.** Every solution from positive initial densities is bounded, and the solutions
   are dissipative: there is a bound, depending on the parameters and the fear level alone, that
   every solution respects from some time on.
5. **Saddle-node bifurcation in the fear level.** At a coexistence equilibrium of a fear level
   `k_s` where the two nullclines are tangent (the Jacobian matrix has determinant `0`) and the
   trace is negative, with Sotomayor's two nondegeneracy conditions, two coexistence equilibria
   near it collide and disappear as `k` crosses `k_s`: on one side there is no coexistence
   equilibrium near it, on the other exactly two. The equilibrium is taken at `k_s` alone, since
   no branch of equilibria continuous at `k_s` reaches both sides of it.
6. **Fear-driven finite-time extinction.** There are parameters, a fear level `k > 0` and an
   initial state from which, at fear level `0`, every solution converges to a locally
   asymptotically stable coexistence equilibrium, while at fear level `k` some solution from that
   same initial state has `u T = 0` for a finite `T > 0`, after which the prey stays extinct and
   the predator decays to `0`. The source says "all trajectories" where this says "some
   solution": from an initial state of positive densities the solution is unique while the prey
   density is positive, and `u' < 0` near `u = 0`, so the two readings agree.

The source's Theorem 3.3(a) asserts a unique coexistence equilibrium for `p + m ≥ 1`, locally
asymptotically stable by the Routh–Hurwitz criterion, and its Theorem 3.3(b) that for `p + m < 1`
there are either two coexistence equilibria or none, the first a saddle and the second locally
asymptotically stable. This statement differs on three points. At `p + m = 1` a coexistence
equilibrium exists only under the inequality above. Stability is stated here under the
Routh–Hurwitz conditions rather than for every `p + m ≥ 1`: the source's printed theorem leaves
out its standing assumption `b > c (1 - p) u ^ (p - 2) v ^ m`, which makes the `(1, 1)` entry of
the Jacobian matrix negative and the trace negative with it, and without that assumption the
trace can be positive (for `p = 0.5`, `m = 0.9`, `a = 1.01`, `b = 0.01`, `c = d = e = 1` and
`k = 0` the equilibrium `(1, 1)` has trace `0.39`). And for `p + m < 1` the two nullclines can be
tangent, which gives exactly one coexistence equilibrium. The Jacobian matrix is the source's,
whose `(1, 1)` entry `a / (1 + k v) - 2 b u - c p u ^ (p - 1) v ^ m` is
`-b u + c (1 - p) u ^ (p - 1) v ^ m` on the prey nullcline.

Source: K. Antwi-Fordjour, R. D. Parshad, H. E. Thompson and S. B. Westaway, "Fear-driven
extinction and (de)stabilization in a predator-prey model incorporating prey herd behavior and
mutual interference", AIMS Mathematics 8 (2023), 3353–3377,
<https://doi.org/10.3934/math.2023173>; read in arXiv:2108.00546: model (2), Theorem 3.3,
Lemma 3.2 (boundedness and dissipativity), Theorem 4.1 (the saddle-node bifurcation at `k_s`),
Theorem 4.2 (the Hopf threshold `kₕ` and its three conditions) and Theorem 5.1 (fear-driven
finite-time extinction). The periodic solutions of item 3 are those of the Hopf bifurcation
theorem (Perko, Chapter 4, Section 4.4), which the source invokes, and the nondegeneracy
conditions of item 5 are those of Sotomayor's theorem (Perko, Chapter 4, Theorem 1, p. 330),
which the source's proof invokes while stating only the tangency and the trace condition. -/
public theorem_wanted equilibria_hopf_and_fear_extinction :
    (∀ (P : Params) (k : ℝ), 0 ≤ k →
      (1 < P.p + P.m → ∃! x : ℝ × ℝ, P.IsCoexistenceEquilibrium k x.1 x.2) ∧
      (P.p + P.m = 1 →
        ((∃ x : ℝ × ℝ, P.IsCoexistenceEquilibrium k x.1 x.2) ↔
            P.c * (P.e / P.d) ^ (P.m / (1 - P.m)) < P.a) ∧
          ∀ x y : ℝ × ℝ, P.IsCoexistenceEquilibrium k x.1 x.2 →
            P.IsCoexistenceEquilibrium k y.1 y.2 → x = y) ∧
      (P.p + P.m < 1 →
        (∀ x y z : ℝ × ℝ, P.IsCoexistenceEquilibrium k x.1 x.2 →
            P.IsCoexistenceEquilibrium k y.1 y.2 → P.IsCoexistenceEquilibrium k z.1 z.2 →
            x = y ∨ x = z ∨ y = z) ∧
          (∀ x : ℝ × ℝ, P.IsCoexistenceEquilibrium k x.1 x.2 →
            (∀ y : ℝ × ℝ, P.IsCoexistenceEquilibrium k y.1 y.2 → y = x) →
            (P.jacobian k x.1 x.2).det = 0) ∧
          ∀ x y : ℝ × ℝ, P.IsCoexistenceEquilibrium k x.1 x.2 →
            P.IsCoexistenceEquilibrium k y.1 y.2 → x.1 < y.1 →
            y.1 < P.a / P.b ∧ (P.jacobian k x.1 x.2).det < 0)) ∧
    (∀ (P : Params) (k u v : ℝ), 0 ≤ k → P.IsCoexistenceEquilibrium k u v →
      ((P.jacobian k u v).trace < 0 → 0 < (P.jacobian k u v).det →
          P.IsLocallyAsymptoticallyStable k u v) ∧
        (0 < (P.jacobian k u v).trace ∨ (P.jacobian k u v).det < 0 →
          ¬ P.IsLyapunovStable k u v)) ∧
    (∀ (P : Params) (u v : ℝ → ℝ) (kh : ℝ), 0 < kh →
      (∀ᶠ k in 𝓝 kh, P.IsCoexistenceEquilibrium k (u k) (v k)) →
      ContinuousAt u kh → ContinuousAt v kh →
      kh = P.hopfThreshold (u kh) (v kh) →
      (P.jacobian kh (u kh) (v kh)).trace = 0 →
      0 < (P.jacobian kh (u kh) (v kh)).det →
      (∀ c : ℝ, HasDerivAt (fun k => (P.jacobian k (u k) (v k)).trace) c kh → c ≠ 0) →
      ∀ ε > 0, ∃ (k T : ℝ) (x y : ℝ → ℝ), |k - kh| < ε ∧ 0 < T ∧
        (∀ t, HasDerivAt x (P.preyRate k (x t) (y t)) t) ∧
        (∀ t, HasDerivAt y (P.predatorRate (x t) (y t)) t) ∧
        (∀ t, x (t + T) = x t ∧ y (t + T) = y t) ∧
        (∃ t, (x t, y t) ≠ (x 0, y 0)) ∧
        ∀ t, dist (x t, y t) (u kh, v kh) < ε) ∧
    (∀ (P : Params) (k : ℝ), 0 ≤ k → ∃ M : ℝ, 0 < M ∧
      ∀ u v : ℝ → ℝ, P.IsSolution k u v → 0 < u 0 → 0 < v 0 →
        (∃ C : ℝ, ∀ t ≥ (0 : ℝ), u t ≤ C ∧ v t ≤ C) ∧
          ∃ T : ℝ, ∀ t ≥ T, u t ≤ M ∧ v t ≤ M) ∧
    (∀ (P : Params) (ks us vs : ℝ), 0 < ks → P.IsCoexistenceEquilibrium ks us vs →
      (P.jacobian ks us vs).det = 0 →
      (P.jacobian ks us vs).trace < 0 →
      ∀ w z : Fin 2 → ℝ, w ≠ 0 → z ≠ 0 →
        P.jacobian ks us vs *ᵥ w = 0 → z ᵥ* P.jacobian ks us vs = 0 →
        z ⬝ᵥ deriv (fun k => P.field k ![us, vs]) ks ≠ 0 →
        z ⬝ᵥ fderiv ℝ (fderiv ℝ (P.field ks)) ![us, vs] w w ≠ 0 →
        ∃ ε > (0 : ℝ), ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ r > (0 : ℝ),
          (∀ k, 0 < σ * (k - ks) → σ * (k - ks) < ε →
            ∀ x y : ℝ, dist (x, y) (us, vs) < r → ¬ P.IsCoexistenceEquilibrium k x y) ∧
          ∀ k, 0 < σ * (ks - k) → σ * (ks - k) < ε →
            ∃ x₁ y₁ x₂ y₂ : ℝ, (x₁, y₁) ≠ (x₂, y₂) ∧
              P.IsCoexistenceEquilibrium k x₁ y₁ ∧ P.IsCoexistenceEquilibrium k x₂ y₂ ∧
              dist (x₁, y₁) (us, vs) < r ∧ dist (x₂, y₂) (us, vs) < r ∧
              ∀ x y : ℝ, P.IsCoexistenceEquilibrium k x y → dist (x, y) (us, vs) < r →
                (x, y) = (x₁, y₁) ∨ (x, y) = (x₂, y₂)) ∧
    (∃ (P : Params) (k u₀ v₀ ustar vstar : ℝ), 0 < k ∧ 0 < u₀ ∧ 0 < v₀ ∧
      P.IsCoexistenceEquilibrium 0 ustar vstar ∧
      P.IsLocallyAsymptoticallyStable 0 ustar vstar ∧
      (∀ u v : ℝ → ℝ, P.IsSolution 0 u v → u 0 = u₀ → v 0 = v₀ →
        Tendsto (fun t => (u t, v t)) atTop (𝓝 (ustar, vstar))) ∧
      ∃ u v : ℝ → ℝ, P.IsSolution k u v ∧ u 0 = u₀ ∧ v 0 = v₀ ∧
        ∃ T > (0 : ℝ), u T = 0 ∧ (∀ t ≥ T, u t = 0) ∧ Tendsto v atTop (𝓝 0))

end WantedExt.Biology.Ecology.HerdFearPredatorPreyWanted
