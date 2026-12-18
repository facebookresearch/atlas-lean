# Weierstrass product for the reciprocal gamma function

Let $\Gamma$ denote the meromorphic continuation of $\int_0^\infty e^{-x}x^{s-1}\,dx$ from $\operatorname{Re}s>0$, and put

$$
\gamma=\lim_{N\to\infty}\left(\sum_{k=1}^{N}\frac1k-\log N\right).
$$

The entire reciprocal of $\Gamma$ is given for every $s\in\mathbb C$ by

$$
\frac{1}{\Gamma(s)}=s\,e^{\gamma s}\prod_{n=1}^{\infty}\left(1+\frac{s}{n}\right)e^{-s/n}.
$$

The product denotes the limit of its partial products in increasing order. At a pole of $\Gamma$, the left-hand side denotes the value zero of its extended reciprocal.

## Depends on

- [Real logarithm](../../elementary-transcendental-functions/exponential-and-logarithmic-functions/real-logarithm/log.md): the logarithm in the definition of the Euler–Mascheroni constant.
- [Entire functions](../../../complex-analysis/entire-functions/growth-of-entire-functions-along-continua/entire.md): the extended reciprocal is complex differentiable on the whole plane.

## Proof depends on

- [Analyticity of the Gamma function](../digamma-and-trigamma-functions/analytic-at-gamma.md): holomorphy of the Gamma factor away from its poles.
- [Euler’s limit for gamma in the right half-plane](euler-limit-for-gamma-in-the-right-half-plane.md): the finite gamma approximant times its reciprocal is one on the right half-plane; both factors have limits there.
- [Explicit harmonic error bound at integers](../../../../NumberTheory/special-numbers/harmonic-numbers/harmonic-numbers-and-the-euler-mascheroni-consta/abs-harmonic-sub-log-sub-euler-mascheron.md): the harmonic sum minus the logarithm tends to the stated constant.
- [Convergence of the regularized gamma product](convergence-of-the-regularized-gamma-product.md): the regularized infinite product defines an entire function on the plane.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): on the connected plane with the nonpositive integers removed, the product of gamma with the proposed entire expression agrees with the constant one on the right half-plane.

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=43), MAT 205A, revision of May 14, 2020, §14, Theorem 31(6),(8)–(9), printed p. 40; derivation and interpretation of the product on pp. 43–44.
