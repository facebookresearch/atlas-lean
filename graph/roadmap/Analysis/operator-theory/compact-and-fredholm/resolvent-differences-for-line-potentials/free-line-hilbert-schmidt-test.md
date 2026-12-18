# Diagonal Hilbert–Schmidt test for the free line resolvent

On complex $L^2(\mathbb R)$ with Lebesgue measure, let $H_0=-d^2/dx^2$ be the self-adjoint operator with domain $H^2(\mathbb R)$, consisting of the $L^2$ functions whose first and second distributional derivatives belong to $L^2$. Let $z\in\mathbb C\setminus\mathbb R$, and let $\kappa$ be the root of $\kappa^2=-z$ with $\operatorname{Re}\kappa>0$. Suppose $k:\mathbb R\to\mathbb C$ is measurable and square integrable on every compact interval. Let $M_k$ be multiplication by $k$ on $\{f\in L^2(\mathbb R):kf\in L^2(\mathbb R)\}$. Then $T=M_k(H_0-zI)^{-1}$ is an everywhere-defined Hilbert–Schmidt operator if and only if $k\in L^2(\mathbb R)$. In that case,

$$
\|T\|_{\mathrm{HS}}^2=\frac{\operatorname{Im}(1/(2\kappa))}{\operatorname{Im}z}\int_{\mathbb R}|k(x)|^2\,dx.
$$

Here $I$ is the identity, and a bounded operator is Hilbert–Schmidt when $\|T\|_{\mathrm{HS}}^2=\sum_j\|Te_j\|^2$ is finite for an orthonormal basis $(e_j)$, with the sum taken over the whole basis.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Operators determined by square-integrable kernels](../../integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), ISBN 978-1-4704-1704-8, §9.2, Lemma 9.12, equations (9.35)–(9.36), p. 229; §9.7, proof of Lemma 9.34, p. 251 (diagonal value of the free Green function).
