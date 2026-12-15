# Uniform radial decay on a homogeneous projective graph

Let $d\ge1$ and $\rho>0$. Let $\eta:\mathbb{R}^d\setminus\{0\}\to\mathbb{R}^d$ be continuously differentiable and positively homogeneous of degree one, let $S$ be a compact subset of the unit sphere that is a finite union of oriented, continuously differentiable $(d-1)$-dimensional pieces, and set

$$
\Gamma_\rho
=
\left\{\eta(t\omega)+it\omega:0<t<\rho,\ \omega\in S\right\}.
$$

Give $\Gamma_\rho$ the orientation induced by increasing $t$ followed by the given orientation of $S$. Let $U$ be a set of unit vectors in $\mathbb{R}^d$. Suppose there is a constant $c>0$ such that

$$
s\mathbin{\cdot}\eta(\omega)\ge c
$$

for every $s\in U$ and $\omega\in S$. Let $\beta\in\mathbb{R}$ satisfy $\beta+d>0$, and let $\phi$ be a measurable amplitude on $\Gamma_\rho$ such that $|\phi(z)|\le C\|z\|^\beta$ for some constant $C>0$.

**Lemma.** For every real $R$ and every $s\in U$, the integral

$$
\int_{\Gamma_\rho}
\exp\!\left(-R s\mathbin{\cdot} z\right)
\phi(z)\,dz_1\wedge\cdots\wedge dz_d
$$

is absolutely convergent. Moreover, there is a constant $C'>0$, independent of $R$ and $s$, such that its absolute value is at most

$$
C'R^{-d-\beta}
$$

for every $R>0$ and every $s\in U$. Thus the integral is $O(R^{-d-\beta})$ uniformly for $s\in U$ as $R\to\infty$. The dot product in the exponential is complex bilinear.

## Depends on

None.

## Proof depends on

- [Polar factorization of a homogeneous projective graph](polar-factorization-of-a-homogeneous-projective-graph.md): separates the finite angular measure from the radial factor $t^{d-1}\,dt$
- [Euler's gamma integral](../../../../../Probability/distributions/continuous/gamma-distribution/gamma-moments/lintegral-rpow-mul-exp-neg-mul-ioi.md): evaluates the exponential radial majorant with $a=\beta+d$ and $r=cR$

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024). Locators refer to the [authors' PDF of this edition](https://acsvproject.com/PemantleWilsonMelczer23.pdf), whose page numbers differ from the printed book's: §11.3, Lemma 11.37(i), eq. (11.14), and its proof, pp. 381–382.
