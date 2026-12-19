/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.MetastableInternalStates
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The mean switching time of a bistable process with a fast internal state

An external variable drifts and diffuses at a rate set by an internal state that jumps quickly
between finitely many values. When the averaged drift is bistable, the external variable stays
near one stable point for a long time and then switches. The WKB form of the quasi-stationary
density gives the principal eigenvalue of the problem with an absorbing boundary at the
unstable point, and the switching time is asymptotically exponential with that rate.

The quasi-potential `Φ`, the pre-exponential factor `Ψ`, the null vectors `ŵ` and `l` of the
Hamiltonian matrix, and the boundary-layer vector `ζ` are carried as data with the equations
that define them, as the page states them.

## Source

J. Newby and J. Chapman, "Metastable behavior in Markov processes with internal states",
*Journal of Mathematical Biology* 69 (2014), 941–976, doi:10.1007/s00285-013-0723-1; read in
the preprint arXiv:1304.6957v2, doi:10.48550/arXiv.1304.6957, whose numbering is used: Section 2
for the coupled process, Section 3 for the WKB expansion, the Hamiltonian, equations (3.21),
(3.22) and (3.30) and the principal-eigenvalue theorem, and Appendix D, equation (D.1), for
the value of `Ψ'` at a fixed point. The page records that the drift sign of the preprint's
(2.8) is a slip; the sign used here is the one its generator (2.10), its deterministic limit
(2.17) and its `h` of (3.18) carry.
-/

@[expose] public section

open Asymptotics Filter Matrix
open scoped Topology

namespace WantedExt.Biology.SystemsBiology.MetastableInternalStatesWanted

open Domains.Biology.SystemsBiology.MetastableInternalStates

/-- `(lam, p)` is an eigenpair of the forward operator at the small parameter `ε`, on the side
`I` of the unstable point, with an absorbing boundary there: the density of each internal
state is twice differentiable and positive inside `I`, vanishes at the unstable point, has zero
total probability flux at the far end of `I`, and satisfies

`(1/ε) ∑_j A(x)_{s j} p_j(x) - (v(s, ·) p_s)'(x) + (ε/(2κ)) (b(s, ·) p_s)''(x) = -lam p_s(x)`,

which is the forward Chapman–Kolmogorov equation of the source's Section 2 at `α_i = 1/ε` and
`α_e = κ/ε`. -/
structure IsAbsorbingEigenpair {M : ℕ} (m : Model M) (ε lam : ℝ) (p : Fin M → ℝ → ℝ)
    (I : Set ℝ) : Prop where
  /-- Each component is twice differentiable. -/
  smooth : ∀ s : Fin M, ContDiff ℝ 2 (p s)
  /-- Each component is positive inside the side. -/
  positive : ∀ s : Fin M, ∀ x ∈ interior I, 0 < p s x
  /-- The density vanishes at the unstable point. -/
  absorbing : ∀ s : Fin M, p s m.xs = 0
  /-- The eigenfunction is integrable on the side, so it is a density there. -/
  integrable : ∀ s : Fin M, MeasureTheory.IntegrableOn (p s) I MeasureTheory.volume
  /-- The total probability flux tends to zero at the unbounded far end: at `-∞` on the lower
  side `(-∞, x*)`, or at `+∞` on the upper side `(x*, ∞)`. -/
  farEndFlux :
    (I = Set.Iio m.xs ∧ Tendsto (fun x => ∑ s : Fin M,
      (m.v s x * p s x - ε / (2 * m.κ) * deriv (fun y => m.b s y * p s y) x)) atBot (𝓝 0)) ∨
    (I = Set.Ioi m.xs ∧ Tendsto (fun x => ∑ s : Fin M,
      (m.v s x * p s x - ε / (2 * m.κ) * deriv (fun y => m.b s y * p s y) x)) atTop (𝓝 0))
  /-- The eigenvalue equation of the forward operator. -/
  eigen : ∀ s : Fin M, ∀ x ∈ interior I,
    ε⁻¹ * (∑ j : Fin M, m.A x s j * p j x)
        - deriv (fun y => m.v s y * p s y) x
        + ε / (2 * m.κ) * deriv (deriv fun y => m.b s y * p s y) x
      = -lam * p s x

/-- The WKB data of a model: the quasi-potential, the pre-exponential exponent, the positive
null vector of the Hamiltonian matrix and its left null vector, with the equations the source
gives them. -/
structure IsWKBData {M : ℕ} (m : Model M) (Φ Ψ : ℝ → ℝ) (w l : ℝ → Fin M → ℝ) : Prop where
  /-- The quasi-potential is twice continuously differentiable, so its values, and not only
  its derivatives, are determined. -/
  potential_smooth : ContDiff ℝ 2 Φ
  /-- The pre-exponential exponent is continuously differentiable, for the same reason. -/
  prefactor_smooth : ContDiff ℝ 1 Ψ
  /-- The quasi-potential solves the Hamiltonian equation along its own derivative. -/
  hamiltonian_zero : ∀ x : ℝ, m.hamiltonian x (deriv Φ x) = 0
  /-- Its derivative vanishes exactly at the fixed points of the averaged drift. -/
  critical : ∀ x : ℝ, deriv Φ x = 0 ↔ m.avgDrift x = 0
  /-- The right null vector is positive, sums to one, and is a null vector of the Hamiltonian
  matrix at the quasi-potential's derivative. -/
  right_null : ∀ x : ℝ, (∀ s : Fin M, 0 < w x s) ∧ (∑ s : Fin M, w x s = 1) ∧
    ∀ i : Fin M, m.hVector w x (deriv Φ x) i = 0
  /-- At a fixed point the right null vector is the quasi-steady-state distribution. -/
  at_fixed : ∀ x ∈ ({m.xm, m.xs, m.xp} : Set ℝ), ∀ s : Fin M, w x s = m.ρ x s
  /-- The left null vector is a left null vector of the same matrix. -/
  left_null : ∀ x : ℝ, ∀ j : Fin M,
    ∑ i : Fin M, l x i * (m.A x + Matrix.diagonal fun s => m.hSymbol s x (deriv Φ x)) i j = 0
  /-- The left null vector is normalized against the right one, so it cannot vanish and the
  solvability condition determines the pre-exponential factor. -/
  left_right_normalized : ∀ x : ℝ, ∑ i : Fin M, l x i * w x i = 1
  /-- The second derivative of the quasi-potential is `-H_x / H_p`. -/
  second_derivative : ∀ x : ℝ, deriv (deriv Φ) x *
    deriv (fun p => m.hamiltonian x p) (deriv Φ x) +
      deriv (fun y => m.hamiltonian y (deriv Φ x)) x = 0
  /-- The pre-exponential exponent solves the solvability condition (3.21) away from the fixed
  points, and at a fixed point takes the limiting value of (D.1). -/
  prefactor : ∀ x : ℝ, deriv Ψ x *
      (∑ i : Fin M, l x i * deriv (fun p => m.hVector w x p i) (deriv Φ x)) =
    (∑ i : Fin M, l x i *
        deriv (fun y => deriv (fun p => m.hVector w y p i) (deriv Φ x)) x) +
      deriv (deriv Φ) x / 2 *
        ∑ i : Fin M, l x i *
          deriv (fun p => deriv (fun q => m.hVector w x q i) p) (deriv Φ x)

/-- **The principal eigenvalue of the absorbing problem** (the principal-eigenvalue theorem of
the source's Section 3).

Let `λ(ε)` be the principal eigenvalue of the forward operator with an absorbing boundary at
the unstable point, on the side of a stable point `x_c`: it carries a positive eigenfunction
vanishing at the unstable point, and no other such eigenvalue is smaller. With `k = e^{-Ψ}`
and `B` the constant of the boundary layer, as the small parameter tends to zero,

`λ(ε) ~ (B/π) √(|Φ''(x*)| Φ''(x_c)) (k(x*)/k(x_c)) exp(-(Φ(x*) - Φ(x_c))/ε)`.

The source's derivation is a formal asymptotic one — a WKB ansatz, a matched boundary layer
at the unstable point and a spectral projection, with the completeness of the eigenfunctions
assumed — so the asymptotic equivalence stated here is not proved there. The page's closing
claim that the mean switching time is asymptotic to `1/λ` is not carried: the mean exit time of
the process is not defined in this module, and writing it as free data would be vacuous.

Source: Newby and Chapman, arXiv:1304.6957v2, Section 3, the principal-eigenvalue theorem
with equations (3.21), (3.22) and (3.30). -/
theorem_wanted principal_eigenvalue_asymptotics
    {M : ℕ} (m : Model M) (hm : m.Valid) (Φ Ψ : ℝ → ℝ) (w l : ℝ → Fin M → ℝ)
    (hw : IsWKBData m Φ Ψ w l) (ζ : Fin M → ℝ) (hζ : m.IsBoundaryLayerVector ζ)
    (xc : ℝ) (hxc : xc = m.xm ∨ xc = m.xp)
    (lam : ℝ → ℝ) (p : ℝ → Fin M → ℝ → ℝ)
    (hlam : ∀ ε > (0 : ℝ), IsAbsorbingEigenpair m ε (lam ε) (p ε)
      (if xc < m.xs then Set.Iio m.xs else Set.Ioi m.xs))
    (hmin : ∀ ε > (0 : ℝ), ∀ μ : ℝ, ∀ q : Fin M → ℝ → ℝ,
      IsAbsorbingEigenpair m ε μ q (if xc < m.xs then Set.Iio m.xs else Set.Ioi m.xs) →
      lam ε ≤ μ) :
    (fun ε => lam ε) ~[𝓝[>] (0 : ℝ)] fun ε : ℝ =>
      m.bConst ζ / Real.pi *
        Real.sqrt (|deriv (deriv Φ) m.xs| * deriv (deriv Φ) xc) *
        (Real.exp (-Ψ m.xs) / Real.exp (-Ψ xc)) *
        Real.exp (-(Φ m.xs - Φ xc) / ε)

end WantedExt.Biology.SystemsBiology.MetastableInternalStatesWanted
