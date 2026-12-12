/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Regression.LeastSquares
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import CSLibExt.MachineLearning.Regression.LeastSquaresMinimizers
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Learning a reaction–diffusion equation from sampled derivatives

The rows describe the smoothed field, not the noisy observations themselves. The ten-column
model has distinct transport monomials; a conservation law imposes identities between their
coefficients, not just simultaneous membership in the selected support. Exact parameter recovery
below concerns the *known*, two-column Fisher–KPP form and noiseless derivative observations.
It is not a guarantee about equation discovery from noisy data.

Nardini et al. select terms by adaptive forward–backward greedy regression, tune the tolerance
on a held-out half of the grid, and prune by deletion and refitting. Their repeated random
splits, forward simulations and AIC comparison are empirical steps, not hypotheses of the
algebraic identities below. This deletion test is distinct from thresholding ridge coefficients.
-/

@[expose] public section

namespace Biology.ReactionDiffusion

open Matrix Cslib.MachineLearning.LeastSquares

/-- Given sampled real values `u`, first spatial derivatives `p` and second spatial derivatives
`q` indexed by the same sample type, the candidate library is the matrix with row
`[p, q, u, u², up, u²p, uq, u²q, p², up²]` at each sample. No ordering of the rows is needed.

Sources: J. T. Nardini et al., *Learning equations from biological data with limited time
samples*, Bull. Math. Biol. 82 (2020), 119, §2.3, eq. (10), doi:10.1007/s11538-020-00794-z. -/
noncomputable def candidateLibrary {ι : Type*} (u p q : ι → ℝ) : Matrix ι (Fin 10) ℝ :=
  fun i => ![p i, q i, u i, u i ^ 2, u i * p i, u i ^ 2 * p i, u i * q i,
    u i ^ 2 * q i, p i ^ 2, u i * p i ^ 2]

/-- On a grid of spatial coordinates `x` and times `t`, the sampled equation for a real
surrogate `u` and ten real coefficients `ξ` is `u_t = Θ ξ` at every grid point, with `Θ`
formed from `u`, `u_x` and `u_xx` there. Space is the first argument of `u`, time the second.
For smooth surrogates `deriv` gives the ordinary partials; as a totalized Lean definition it
is zero where the respective one-variable derivative does not exist.

Sources: Nardini et al., Bull. Math. Biol. 82 (2020), 119, §§2.2–2.3, eqs. (10)–(11),
doi:10.1007/s11538-020-00794-z. -/
def FitsSampledEquation {I J : Type*} (x : I → ℝ) (t : J → ℝ) (u : ℝ → ℝ → ℝ)
    (ξ : Fin 10 → ℝ) : Prop :=
  let Θ := candidateLibrary (fun ij : I × J => u (x ij.1) (t ij.2))
    (fun ij => deriv (fun z => u z (t ij.2)) (x ij.1))
    (fun ij => deriv (deriv (fun z => u z (t ij.2))) (x ij.1))
  ∀ ij : I × J, deriv (u (x ij.1)) (t ij.2) = (Θ *ᵥ ξ) ij

/-- At all sampled values `u`, slopes `p` and curvatures `q`, the ten coefficients
`(0,D,r,-r,0,0,0,0,0,0)` give `Dq + ru(1-u)` for arbitrary real `D` and `r` (carrying
capacity normalized to one).

Sources: derived here from Nardini et al., Bull. Math. Biol. 82 (2020), 119, §2.3,
example following eq. (11), doi:10.1007/s11538-020-00794-z. -/
theorem candidateLibrary_fisherKPP {ι : Type*} (u p q : ι → ℝ) (D r : ℝ) :
    candidateLibrary u p q *ᵥ ![0, D, r, -r, 0, 0, 0, 0, 0, 0] =
      fun i => D * q i + r * u i * (1 - u i) := by
  funext i
  simp [candidateLibrary, mulVec]
  ring

/-- On any space–time grid and for any real surrogate, the sampled library equation at
coefficients `(0,D,r,-r,0,0,0,0,0,0)` holds exactly when the normalized Fisher–KPP equation
holds in its partial derivatives at each sampled point. Away from differentiability the same
identity uses Lean's totalized derivatives on both sides.

Sources: derived here from Nardini et al., Bull. Math. Biol. 82 (2020), 119, §2.3,
eqs. (10)–(11), doi:10.1007/s11538-020-00794-z. -/
theorem fitsSampledEquation_fisherKPP_iff {I J : Type*} (x : I → ℝ) (t : J → ℝ)
    (u : ℝ → ℝ → ℝ) (D r : ℝ) :
    FitsSampledEquation x t u ![0, D, r, -r, 0, 0, 0, 0, 0, 0] ↔
      ∀ ij : I × J, deriv (u (x ij.1)) (t ij.2) =
        D * deriv (deriv (fun z => u z (t ij.2))) (x ij.1) +
        r * u (x ij.1) (t ij.2) * (1 - u (x ij.1) (t ij.2)) := by
  simp only [FitsSampledEquation, candidateLibrary_fisherKPP]

/-- For a real fitted density vector and its spatial derivatives at `m` samples, prune the
nonzero terms of an estimated ten-vector `ξ` by deleting one column at a time. For column
`j`, `refit j` supplies the nine coefficients re-estimated without that column (not merely
`ξ` with one entry erased). Retain `j` if the new residual sum of squares strictly increases
and is at least `1.05` times the original. At zero baseline this requires a positive residual;
at positive baseline a rise of exactly five percent qualifies.

Sources: Nardini et al., Bull. Math. Biol. 82 (2020), 119, §2.3, pruning after eq. (11),
doi:10.1007/s11538-020-00794-z; zero-baseline convention made explicit here. -/
noncomputable def prunedSupport {m : ℕ} (u p q ut : Fin m → ℝ) (ξ : Fin 10 → ℝ)
    (refit : Fin 10 → Fin 9 → ℝ) : Finset (Fin 10) := by
  classical
  let Θ := candidateLibrary u p q
  let full := rss Θ ut ξ
  exact Finset.univ.filter fun j =>
    let reduced := rss (Θ.submatrix id j.succAbove) ut (refit j)
    ξ j ≠ 0 ∧ full < reduced ∧ 21 * full ≤ 20 * reduced

/-- If `u` and its spatial derivative are differentiable at `x`, the derivative of the flux
`(a + bu + cu²)u_x` there is `a u_xx + b(u_x² + u u_xx) + c(2u u_x² + u² u_xx)`, for
arbitrary real coefficients `a,b,c`. Only derivatives at the specified point are used.

Sources: derived here by the product rule from the conservation-form discussion in Nardini
et al., Bull. Math. Biol. 82 (2020), 119, §2.3, doi:10.1007/s11538-020-00794-z. -/
theorem hasDerivAt_quadraticFlux (a b c : ℝ) {u : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hd : DifferentiableAt ℝ (deriv u) x) :
    HasDerivAt (fun z => (a + b * u z + c * u z ^ 2) * deriv u z)
      (a * deriv (deriv u) x + b * (deriv u x ^ 2 + u x * deriv (deriv u) x) +
        c * (2 * u x * deriv u x ^ 2 + u x ^ 2 * deriv (deriv u) x)) x := by
  have h := (((hasDerivAt_const x a).add (hu.hasDerivAt.const_mul b)).add
    ((hu.hasDerivAt.pow 2).const_mul c)).mul hd.hasDerivAt
  convert h using 1
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

/-- For real coefficients `A,B,C,E,F`, the transport polynomial in the value `u`, slope `p`
and curvature `q` has the quadratic flux form for **all** real triples exactly when `B=C`
and `E=2F`. Equality only on a particular sampled trajectory need not identify coefficients.

Sources: derived here from the product rule for the flux in Nardini et al., Bull. Math.
Biol. 82 (2020), 119, §2.3, doi:10.1007/s11538-020-00794-z. -/
theorem transport_eq_quadraticFlux_iff (A B C E F : ℝ) :
    (∃ a b c : ℝ, ∀ u p q : ℝ,
      A*q + B*p^2 + C*u*q + E*u*p^2 + F*u^2*q =
        (a + b*u + c*u^2)*q + (b + 2*c*u)*p^2) ↔ B = C ∧ E = 2 * F := by
  constructor
  · rintro ⟨a, b, c, h⟩
    have h₀ := h 0 0 1
    have h₁ := h 1 0 1
    have h₂ := h (-1) 0 1
    have h₃ := h 0 1 0
    have h₄ := h 1 1 0
    norm_num at h₀ h₁ h₂ h₃ h₄
    constructor <;> linarith
  · rintro ⟨hBC, hEF⟩
    refine ⟨A, C, F, fun u p q => ?_⟩
    rw [hBC, hEF]
    ring

/-- The known-form Fisher–KPP library for normalized density `u` and curvature `q` has rows
`[u(1-u), q]` and thus orders the coefficients as growth rate first, diffusivity second.

Sources: Nardini et al., Bull. Math. Biol. 82 (2020), 119, §2.4, two-column library,
doi:10.1007/s11538-020-00794-z. -/
noncomputable def fisherKPPLibrary {ι : Type*} (u q : ι → ℝ) : Matrix ι (Fin 2) ℝ :=
  fun i => ![u i * (1 - u i), q i]

private theorem fisherKPPLibrary_fit {m : ℕ} {u q ut : Fin m → ℝ} {r D : ℝ}
    (h : ∀ i, ut i = D * q i + r * u i * (1 - u i)) :
    fisherKPPLibrary u q *ᵥ ![r, D] = ut := by
  funext i
  rw [h i]
  simp [fisherKPPLibrary, mulVec]
  ring

/-- For exact sampled Fisher–KPP data `ut = Dq + ru(1-u)`, the residual sum of squares of
the known-form two-column fit is zero at `(r,D)`, without any independence assumption.

Sources: derived here from the fit of Nardini et al., Bull. Math. Biol. 82 (2020), 119,
§2.4, doi:10.1007/s11538-020-00794-z. -/
theorem fisherKPP_zero_residual {m : ℕ} {u q ut : Fin m → ℝ} {r D : ℝ}
    (h : ∀ i, ut i = D * q i + r * u i * (1 - u i)) :
    rss (fisherKPPLibrary u q) ut ![r, D] = 0 := by
  simp [rss, fisherKPPLibrary_fit h]

/-- For exact sampled data `ut = Dq + ru(1-u)` and linearly independent sampled columns
`u(1-u)` and `q`, a vector minimizes the known-form residual sum of squares over all pairs
if and only if it is `(r,D)`. The fit is unregularized; there is no assertion about noisy
measurements or identification of the support of the larger library.

Sources: derived here from Nardini et al., Bull. Math. Biol. 82 (2020), 119, §2.4,
doi:10.1007/s11538-020-00794-z. -/
theorem fisherKPP_minimizer_iff {m : ℕ} {u q ut : Fin m → ℝ} {r D : ℝ}
    (h : ∀ i, ut i = D * q i + r * u i * (1 - u i))
    (hind : LinearIndependent ℝ (fisherKPPLibrary u q).col) (w : Fin 2 → ℝ) :
    IsMinOn (rss (fisherKPPLibrary u q) ut) Set.univ w ↔ w = ![r, D] := by
  have hfit := fisherKPPLibrary_fit h
  have hn := congrArg (fisherKPPLibrary u q).transpose.mulVec hfit
  constructor
  · intro hw
    apply mulVec_injective_iff.mpr hind
    exact (mem_rssMinimizers_iff_fit_eq hn w).mp (fun z => hw (Set.mem_univ z))
  · rintro rfl z _
    exact rss_le_of_normal hn z

end Biology.ReactionDiffusion
