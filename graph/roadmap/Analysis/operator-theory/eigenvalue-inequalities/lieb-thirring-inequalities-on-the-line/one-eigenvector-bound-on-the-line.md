# One-eigenvector Lieb–Thirring bound on the line

Let $\gamma > 1/2$, and let $W \ge 0$ almost everywhere be a real function in $L^{\gamma + 1/2}(\mathbb R)$. If $W$ has a [weak eigenvector](weak-eigenvectors-and-spectral-moments-on-the-line.md) at the energy $-k^2$ with $k > 0$, then

$$
k^{2 \gamma} \le C_\gamma \int_{\mathbb R} W^{\gamma + 1/2}, \qquad
C_\gamma = \left( \frac{\gamma - 1/2}{\gamma + 1/2} \right)^{\gamma - 1/2} \frac{\Gamma(\gamma + 1)}{\sqrt \pi\, \Gamma(\gamma + 3/2)} .
$$

The constant is best possible: with $r = (\gamma - 1/2)^{-1}$, the function

$$
W_\gamma(x) = (r + 1) \operatorname{sech}^2(r x)
$$

has the weak eigenvector $u(x) = \operatorname{sech}(r x)^{1/r}$ at the energy $-1$, and $C_\gamma \int_{\mathbb R} W_\gamma^{\gamma + 1/2} = 1$.

## Depends on

- [Weak eigenvectors and moments of negative eigenvalues on the line](weak-eigenvectors-and-spectral-moments-on-the-line.md)

## Proof depends on

- [Convexity via the tangent-plane inequality](../../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convex-on-iff-forall-le-add-fderiv-withi.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The beta integral in terms of the gamma function](../../../special-functions/gamma-function/gamma-beta-relation.md)

## Expansion

A good expansion gives pages for the regularity of weak eigenvectors, whose derivatives are locally absolutely continuous, and for the behaviour of the quotient $u'/u$ at the two ends of an interval on which a real weak eigenvector is positive.

## Sources

- R. L. Frank, D. Gontier and M. Lewin, *The nonlinear Schrödinger equation for orthonormal functions II: application to Lieb–Thirring inequalities*, Comm. Math. Phys. 384 (2021), 1783–1828, <https://doi.org/10.1007/s00220-021-04039-5>, Section 1.1.3 (not read; unverified), for the one-bound-state constant.

The proof does not use this work; the main result is derived here.
