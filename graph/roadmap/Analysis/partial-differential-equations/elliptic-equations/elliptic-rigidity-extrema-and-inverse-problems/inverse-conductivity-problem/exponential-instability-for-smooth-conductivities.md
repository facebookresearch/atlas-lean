# Mandache's exponential instability theorem for smooth conductivities

Let $d\ge 2$ and $m\ge 1$ be integers, let $B=B(0,1)\subset\mathbb R^d$ be the open unit ball, and fix a real $\beta>(2d-1)/d$. Consider real conductivities $\gamma\in C^\infty(\overline B)$ with $1/2\le\gamma\le 2$ and $\gamma=1$ on $\overline B\setminus B(0,1/2)$. Write $\Lambda_\gamma$ for the weak Dirichlet-to-Neumann map of $\nabla\cdot(\gamma\nabla u)=0$ in $B$. Use the operator norm on

$$
Y=\mathcal B\bigl(H^{1/2}(\partial B),H^{-1/2}(\partial B)\bigr)
$$

with the spectral Sobolev norms on the sphere. The $C^m(\overline B)$ norm is the maximum of the uniform norms of all partial derivatives of orders $0$ through $m$.

There are constants $M,\varepsilon_0>0$ depending only on $d,m,\beta$ such that for every $0<\varepsilon<\varepsilon_0$ there exist two such conductivities $\gamma_1,\gamma_2$ satisfying

$$
\|\gamma_j\|_{C^m(\overline B)}\le M\quad(j=1,2),\qquad
\|\gamma_1-\gamma_2\|_{L^\infty(B)}\ge\varepsilon,
$$

$$
\|\Lambda_{\gamma_1}-\Lambda_{\gamma_2}\|_Y
\le \exp\!\bigl(-\varepsilon^{-1/(\beta m)}\bigr).
$$

There is no uniform Hölder stability estimate, including a Lipschitz estimate, on bounded smoothness classes. More precisely, for $X=C^m(\overline B)$ or $X=H^s(B)$ with fixed real $s$, there is an $R>0$ for which no $K>0$ and $0<\alpha\le 1$ satisfy

$$
\|\gamma_1-\gamma_2\|_{L^\infty(B)}
\le K\|\Lambda_{\gamma_1}-\Lambda_{\gamma_2}\|_Y^\alpha
$$

for all such conductivities with $\|\gamma_j\|_X\le R$ for $j=1,2$. Here $H^s(B)$ has the restriction norm from $H^s(\mathbb R^d)$.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Essential supremum of a function](../../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md)
- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Half-order Sobolev norms in a spherical harmonic basis](spherical-harmonic-half-order-norms.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [The Fourier Sobolev space $H^s(\mathbb R^n)$](../../../../function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md)

## Proof depends on

- [Packing smooth conductivities in the uniform norm](smooth-conductivity-packing.md)
- [Covering Dirichlet-to-Neumann maps of interior conductivity perturbations](conductivity-dtn-covering.md)
- [Separated inputs with nearby measurements](separated-inputs-with-nearby-measurements.md)
- [A polynomial divided by the exponential tends to zero](../../../../asymptotic-analysis/growth-rates-and-asymptotic-scales/polynomial-growth-is-slower-than-exponential-gro/a-polynomial-divided-by-the-exponential-tends-to.md)
- [A smooth compactly supported cutoff](../../../../calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md)
- [Weighted $L^2$ realization of $H^s(\mathbb R^n)$](../../../../function-spaces/fourier-sobolev-spaces/weighted-fourier-realization.md)
- [Fourier formula for weak derivatives in $H^s(\mathbb R^n)$](../../../../function-spaces/fourier-sobolev-spaces/fourier-formula-for-weak-sobolev-derivatives.md)

## Sources

- N. Mandache, [*Exponential instability in an inverse problem for the Schrödinger equation*](https://iopscience.iop.org/article/10.1088/0266-5611/17/5/313), Inverse Problems 17 (2001), 1435–1444, Theorems 1 and 2 (not read; unverified).
- M. Di Cristo and L. Rondi, [*Examples of exponential instability for elliptic inverse problems*](https://arxiv.org/pdf/math/0303126v1#page=2), arXiv:math/0303126v1 (2003), §1, pp. 2–3, for the conductivity instability attributed to Mandache; §3, Theorem 3.1 and Remark 3.3, pp. 18–20, for the abstract instability exponents.
- H. Koch, A. Rüland and M. Salo, [*On instability mechanisms for inverse problems*](https://arxiv.org/pdf/2012.01855v3#page=5), Ars Inveniendi Analytica (2021), Paper No. 7, §1.1, pp. 4–5, for the Schrödinger potential version, and §3.1, pp. 17–19, for the comparison of packing and covering numbers.
