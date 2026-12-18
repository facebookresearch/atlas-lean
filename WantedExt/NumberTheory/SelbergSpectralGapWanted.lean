/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.ModularForms.SelbergSpectralGap

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.NumberTheory.SelbergSpectralGap

/-!
# Catalogue bounds for the Selberg congruence spectral-gap constant

The frozen catalogue bounds for constant C61a as proof requests against
`selbergConstant`, the supremum over congruence subgroups of the
exceptional-eigenvalue gap `√(max (0, 1/4 - λ₁(Γ)))` in the smooth
`L²` eigenfunction model of the provider.

The provider proves the elementary bounds `0 ≤ C₆₁ ≤ 1/2` (the
catalogue's trivial lower row `0`) and the equivalence of `C₆₁ = 0` with
the absence of exceptional eigenvalues. The requests below are the
catalogue's two upper rows, in eigenvalue form and in the derived gap
form: Selberg's theorem `λ₁(Γ) ≥ 3/16` (so `C₆₁ ≤ 1/4`) and the
Kim--Sarnak bound `λ₁(Γ) ≥ 975/4096 = 1/4 - (7/64)^2` (so
`C₆₁ ≤ 7/64`). The model-scope gaps recorded in the provider apply:
no self-adjoint spectral theory, discreteness below `1/4`, or
covering-independence of the `L²` condition is formalized.
-/

/-- **Selberg's 3/16 theorem.** Let $\Gamma$ be a congruence subgroup of
$\mathrm{SL}(2, \mathbb{Z})$ and let $\lambda$ be a real eigenvalue of the hyperbolic Laplacian
$\Delta$ for $\Gamma$, that is, $\Delta f = \lambda f$ for some nonzero, twice continuously
differentiable, $\Gamma$-invariant function $f$ on the upper half plane that is square-integrable
on $\Gamma \backslash \mathbb{H}$. Then $\lambda$ does not lie in the open interval
$(0, 3/16)$: either $\lambda \le 0$ or $\lambda \ge 3/16$.

Source: Selberg, as recorded in Luo--Rudnick--Sarnak (1995): every
eigenvalue of a congruence subgroup in the model is either `0`-side
excluded or at least `3/16`; stated here as the absence of eigenvalues in
`(0, 3/16)`. -/
theorem_wanted selberg_threeSixteenths_wanted
    (Γ : Subgroup SL(2, ℤ)) (hΓ : IsCongruenceSubgroup Γ) (lam : ℝ)
    (hlam : IsEigenvalue Γ lam) :
    ¬ (0 < lam ∧ lam < 3 / 16)

/-- **Selberg's bound on the spectral-gap constant.** Selberg's congruence spectral-gap constant
$C_{61}$ is at most $1/4$.

Source: Selberg's theorem `λ₁(Γ) ≥ 3/16`, catalogue upper row
`C₆₁ ≤ 1/4`. -/
theorem_wanted selbergUpperBound_wanted :
    selbergConstant ≤ 1 / 4

/-- **Kim–Sarnak eigenvalue bound.** Let $\Gamma$ be a congruence subgroup of
$\mathrm{SL}(2, \mathbb{Z})$ and let $\lambda$ be a real eigenvalue of the hyperbolic Laplacian
$\Delta$ for $\Gamma$, that is, $\Delta f = \lambda f$ for some nonzero, twice continuously
differentiable, $\Gamma$-invariant function $f$ on the upper half plane that is square-integrable
on $\Gamma \backslash \mathbb{H}$. Then $\lambda$ does not lie in the open interval
$(0, 975/4096)$: either $\lambda \le 0$ or $\lambda \ge 975/4096$.

Source: Kim--Sarnak (2003), as recorded in
Kim--Ramakrishnan (2003): no eigenvalue of a congruence subgroup lies in
`(0, 975/4096)`. -/
theorem_wanted kimSarnak975_wanted
    (Γ : Subgroup SL(2, ℤ)) (hΓ : IsCongruenceSubgroup Γ) (lam : ℝ)
    (hlam : IsEigenvalue Γ lam) :
    ¬ (0 < lam ∧ lam < 975 / 4096)

/-- **Kim–Sarnak bound on the spectral-gap constant.** Selberg's congruence spectral-gap constant
$C_{61}$ is at most $7/64$.

Source: Kim--Sarnak bound `λ₁(Γ) ≥ 975/4096 = 1/4 - (7/64)^2`,
catalogue best upper row `C₆₁ ≤ 7/64`. -/
theorem_wanted kimSarnakUpperBound_wanted :
    selbergConstant ≤ 7 / 64

/-- **Selberg's eigenvalue conjecture.** Selberg's congruence spectral-gap constant $C_{61}$
equals $0$, where $C_{61}$ is the supremum over all congruence subgroups
$\Gamma \subseteq \mathrm{SL}(2, \mathbb{Z})$ of
$\theta(\Gamma) = \sqrt{\max(0, 1/4 - \lambda_1(\Gamma))}$ in the smooth $L^2$ eigenfunction
model of `MathlibExt.NumberTheory.ModularForms.SelbergSpectralGap`.

Since `selbergConstant_eq_zero_iff` is proved in
`MathlibExt.NumberTheory.ModularForms.SelbergSpectralGap`, this equality is equivalent to
`SelbergEigenvalueConjecture`: no congruence subgroup has a nonzero hyperbolic Laplacian
eigenvalue in $(0, 1/4)$. As of 13 December 2026, *Optimization Constants in Mathematics*
(constant 61a, commit `e43a740f04d2439fee8818e1def909ad3f679ae9`) records the
established range $0 \le C_{61} \le 7/64$ (Kim and Sarnak, Appendix 2 of Kim 2003), and
Selberg's eigenvalue conjecture remains open; this `theorem_wanted` target neither proves nor
assumes it.

Source: W. Luo, Z. Rudnick and P. Sarnak, *On Selberg's eigenvalue conjecture*, Geometric and
Functional Analysis **5**(2) (1995), 387–401, https://doi.org/10.1007/BF01895672; H. H. Kim,
*Functoriality for the exterior square of $\mathrm{GL}_4$ and the symmetric fourth of
$\mathrm{GL}_2$* (with Appendix 1 by D. Ramakrishnan and Appendix 2 by H. H. Kim and
P. Sarnak), Journal of the American Mathematical Society **16**(1) (2003), 139–183,
https://doi.org/10.1090/S0894-0347-02-00410-1; D. Davis, P. Ivanisvili, T. Tao and contributors,
*Optimization Constants in Mathematics* (2026), constant 61a at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/61a.md. -/
public theorem_wanted selbergEigenvalueConjecture_holds :
    selbergConstant = 0

end MathlibExt.NumberTheory.SelbergSpectralGap
