# Sobolev approximation preserves pairings with whole-space tests

**Lemma (Kinnunen, §1.9, Theorem 1.25, proof, p. 22).** Let $\Omega\subseteq\mathbb R^n$ be open and $1\le p<\infty$. Let $u\in W^{1,p}_0(\Omega)$ and let $(u_m)_{m\ge 1}$ be a sequence of smooth functions compactly supported in $\Omega$ with $u_m\to u$ in $W^{1,p}(\Omega)$. For every smooth compactly supported function $\varphi$ on $\mathbb R^n$ and every $j=1,\ldots,n$, one has

$$
\lim_{m\to\infty}\int_\Omega u_m\,\partial_j\varphi\,dx=\int_\Omega u\,\partial_j\varphi\,dx,
\qquad
\lim_{m\to\infty}\int_\Omega (D_j u_m)\,\varphi\,dx=\int_\Omega (D_j u)\,\varphi\,dx.
$$

Here $D_j$ denotes the $j$th weak partial derivative, and $\partial_j\varphi$ is the classical partial derivative. Let $p'$ be the conjugate exponent to $p$, with $p'=\infty$ when $p=1$. Hölder's inequality bounds the absolute differences in the first and second limits by, respectively,

$$
\|u_m-u\|_{L^p(\Omega)}\,\|\partial_j\varphi\|_{L^{p'}(\mathbb R^n)},
\qquad
\|D_j u_m-D_j u\|_{L^p(\Omega)}\,\|\varphi\|_{L^{p'}(\mathbb R^n)}.
$$

The test-function factors are finite by smoothness and compact support. The other factors tend to zero by convergence in the Sobolev norm.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Weak partial derivative on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Hölder's inequality with an essentially bounded factor](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.9, Theorem 1.25, proof, p. 22](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=25) (the two Hölder estimates and limits).
- Kinnunen, [§1.2, Definition 1.8 and the norm following it, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7) (the function and derivative terms in the Sobolev norm).
