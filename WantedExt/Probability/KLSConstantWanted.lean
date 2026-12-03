/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# KLS constant for log-concave measures
-/
module

public import MathlibExt.Probability.Geometry.KLS
public import Batteries.Util.ProofWanted

@[expose] public section

open MeasureTheory
open scoped ENNReal
open MathlibExt.Probability.ThinShell
open MathlibExt.Probability.KLS

namespace MathlibExt.Probability.KLSConstantWanted

/-- The KLS conjecture asks for a finite bound uniform in every positive dimension.

Source: optimizationproblems `constants/20c.md`, definition and KLS conjecture. -/
def conjecture : Prop := klsConstant < ⊤

/-- The half-space formulation compares genuine cut infima by one universal factor.

Source: optimizationproblems `constants/20c.md`, stronger half-space formulation. -/
def halfspaceConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ →
      inverseCheegerConstant μ ≤ ENNReal.ofReal C * inverseHalfspaceCheegerConstant μ

/--
Claimed to hold (unrefereed): Both registered isotropic targets hold by the Bizeul-Klartag-Lehec Poincare
bound, reverse Cheeger comparison, and the one-dimensional marginal estimate in Klartag-Lehec,
arXiv:2406.01324. This records only the registered targets as reported, unrefereed. Retained
companion definitions are not promoted to proved or wanted assertions; no external proof was
replayed or imported by this migration. This target is claimed to hold (unrefereed): BKL Theorem 1.1: C_P(mu) <= C for all
isotropic log-concave mu. Klartag-Lehec lecture notes (arXiv:2406.01324, opened), Definition 8:
psi_mu is the least C with min(mu A, 1 - mu A) <= C mu+(A) for every measurable A, where mu+(A)
= liminf (mu(A_eps \ A))/eps and A_eps is the set of points at distance <= eps from A. That is
exactly atlas inverseCheegerConstant: same closed thickening, same liminf as eps -> 0+, cuts
with mu A in {0, 1} contribute nothing. The notes' reverse-Cheeger bound psi_mu^2 <~ C_P(mu) for
log-concave mu (text before Corollary 21, citing Buser, Ledoux, E. Milman, with a proof sketch
in Section 3.2) then gives a uniform bound on psi_mu, so klsConstant < infinity. Source: P.
Bizeul, B. Klartag, J. Lehec, arXiv:2610.05474, Theorem 1.1, https://arxiv.org/abs/2610.05474;
B. Klartag, J. Lehec, Isoperimetric inequalities in high-dimensional convex sets,
arXiv:2406.01324: Proposition 4, Definition 8, reverse-Cheeger statement before Corollary 21,
https://arxiv.org/abs/2406.01324. Moved from `OpenConjectures/Probability/KLSConstant`.
-/
public theorem_wanted conjecture_holds : conjecture

/--
Claimed to hold (unrefereed): Both registered isotropic targets hold by the Bizeul-Klartag-Lehec Poincare
bound, reverse Cheeger comparison, and the one-dimensional marginal estimate in Klartag-Lehec,
arXiv:2406.01324. This records only the registered targets as reported, unrefereed. Retained
companion definitions are not promoted to proved or wanted assertions; no external proof was
replayed or imported by this migration. This target is claimed to hold (unrefereed): Klartag-Lehec notes, Proposition 4
(opened): an isotropic log-concave density rho on R satisfies rho(x) <= C e^(-c|x|) <= C with
universal C. For isotropic log-concave mu on R^n and a unit vector theta, the law of <theta, x>
is log-concave (Prekopa-Leindler; the notes do the uniform convex-body case via Brunn-Minkowski
at their Section 'rho_theta') with mean 0 and variance 1, so it has such a density rho. Take the
half-space A = {<theta,x> <= med}, a genuine closed half-space with nonzero normal. Then mu A =
1/2, A_eps = {<theta,x> <= med + eps}, and (mu(A_eps) - mu(A))/eps = (1/eps) times the integral
of rho over [med, med + eps], which tends to rho(med): a log-concave density is continuous on
the interior of its support, and the median is interior. So halfspaceCheegerCoefficient <= 2
rho(med) <= 2C and inverseHalfspaceCheegerConstant >= 1/(2C). With K the uniform bound from the
first target, inverseCheegerConstant <= K <= (2CK) inverseHalfspaceCheegerConstant, so C' = 2CK
> 0 is the required universal constant. Source: P. Bizeul, B. Klartag, J. Lehec,
arXiv:2610.05474, Theorem 1.1, https://arxiv.org/abs/2610.05474; B. Klartag, J. Lehec,
Isoperimetric inequalities in high-dimensional convex sets, arXiv:2406.01324: Proposition 4,
Definition 8, reverse-Cheeger statement before Corollary 21, https://arxiv.org/abs/2406.01324.
Moved from `OpenConjectures/Probability/KLSConstant`.
-/
public theorem_wanted halfspaceConjecture_holds : halfspaceConjecture

end MathlibExt.Probability.KLSConstantWanted
