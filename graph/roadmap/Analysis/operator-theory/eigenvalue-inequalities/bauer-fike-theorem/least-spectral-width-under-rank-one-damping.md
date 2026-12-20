# Least spectral width under rank-one damping

Let $H$ be Hermitian on $\mathbb C^n$, $n\ge2$. Damp a single unit direction $v$ with strength $\gamma>0$, so the perturbed matrix is $K=H-i\gamma vv^*$. Write its eigenvalues, with algebraic multiplicities, as $x_j-i y_j$. Prescribe positive numbers $d_1,\ldots,d_n$ and require a labeling for which $y_j\ge d_j$ for every $j$. The floors bound $-\operatorname{Im}z_j=y_j$. In the convention $z_j=E_j-i\Gamma_j/2$ they read $\Gamma_j\ge 2d_j$. They are not uniform exponential bounds on the norm of an evolution. Both $H$ and the damping channel and strength may vary.

The least possible width $W=\lambda_{\max}(H)-\lambda_{\min}(H)$ is the unique $W_*>0$ solving

$$\sum_{j=1}^n 2\arctan\frac{W_*}{2d_j}=(n-1)\pi.$$

Equality holds exactly when the damped eigenvalues are $m-i d_j$ for a common real $m$, the midpoint of the undamped band. For each $m$ there is exactly one such realization up to a simultaneous unitary change of basis (the phase of $v$ does not affect the channel); its strength is $\sum_j d_j$. If all floors equal $d$, the least width is $2d\cot(\pi/(2n))$ and at equality the damped matrix has a single Jordan block of size $n$.

For fixed floors, if $W=W_*+\varepsilon$ and $m$ is the actual midpoint, then for sufficiently small $\varepsilon\ge0$ every admissible labeling satisfies

$$0\le y_j-d_j\le C\varepsilon,\qquad |x_j-m|\le C\sqrt\varepsilon.$$

The constants can depend on the floors and dimension. Both orders are sharp, even with those quantities fixed.

## Proof depends on

- [Scalar spectral measure of a vector](../../spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): the weights of the unit vector $v$ at the eigenvalues of $H$.
- [Multiplicative matrix determinant lemma for invertible matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/block-determinants-and-schur-complements/matrix-determinant-lemma/det-add-vec-mul-vec-of-is-unit-det.md): the characteristic polynomial of $K$ in terms of that of $H$ and these weights.
- [Implicit function theorem](../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): smooth dependence of the undamped eigenvalues on a parameter, for the square-root sharpness.

## Expansion

This page keeps the least-width equation. A good expansion first gives its proof a prerequisite page, linked here under `## Proof depends on`:

- the reconstruction of $(H,v,\gamma)$, up to unitary equivalence, from any damped spectrum strictly below the real axis, including that the undamped eigenvalues are then simple and the weights of $v$ positive.

It then gives each other result its own planned page depending on this one:

- the equality case, with uniqueness of the extremal realization up to unitary change of basis and its strength $\sum_j d_j$;
- the equal-floor width $2d\cot(\pi/(2n))$ with a single Jordan block at equality;
- the linear and square-root stability estimates near the least width;
- the sharpness of both orders.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=62), AMS Graduate Studies in Mathematics 157 (2014), (1.29), printed p. 50, for orthogonal projections, and (2.16)–(2.18), printed p. 67, for the quadratic form, polarization and Hermitian conventions. The rank-one damping model is a hypothesis; the width optimization, reconstruction, rigidity and examples are deductions here.
