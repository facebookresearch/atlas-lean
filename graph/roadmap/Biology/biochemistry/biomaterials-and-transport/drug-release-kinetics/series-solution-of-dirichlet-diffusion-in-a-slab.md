# Series solution of Dirichlet diffusion in a slab

Let $\ell > 0$, $D > 0$ and constants $c_1 \ne c_0$. Let $c(x,t)$ be the [solution](../../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/weak-solutions-of-the-one-dimensional-heat-equation.md) (classical for $t > 0$, attaining the initial value in [$L^2(0, 2\ell)$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)) of $c_t = D c_{xx}$ on $0 < x < 2\ell$, $t > 0$, with $c(x,0) = c_1$ for $0 < x < 2\ell$ and $c(0,t) = c(2\ell,t) = c_0$ for $t > 0$. Then, for $0 \le x \le 2\ell$ and $t > 0$,

$$
\frac{c - c_0}{c_1 - c_0} = \frac{4}{\pi}\sum_{k=0}^{\infty}\frac{1}{2k+1}\sin\frac{(2k+1)\pi x}{2\ell} \exp\left(-\frac{(2k+1)^2\pi^2 D t}{4\ell^2}\right).
$$

## Depends on

- [Weak solutions of the one-dimensional heat equation](../../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/weak-solutions-of-the-one-dimensional-heat-equation.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Orthonormality of the sine basis on the unit interval](../../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-product-integral.md)
- [Sine coefficients of a constant initial datum](sine-coefficients-of-a-constant-initial-datum.md)
- [Single-mode solution of the Dirichlet heat equation](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/single-mode-solution-of-the-dirichlet-heat-equation.md)
- [Weak solutions of the one-dimensional heat equation](../../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/weak-solutions-of-the-one-dimensional-heat-equation.md)

## Expansion

- Prove that the series and its $x$- and $t$-derivatives converge uniformly on $[0,2\ell]\times[t_0,\infty)$ for every $t_0>0$ (not covered in Mircioiu et al., 2019, Appendix A).
- Prove that $c_0+(c_1-c_0)S$, where $S$ is the sum of the series, is a solution of the problem in the sense of the statement (stated without proof in Mircioiu et al., 2019, Appendix A, Eqs. (A15)–(A18)).
- Prove that the problem has at most one solution in the sense of the statement (stated without proof in Mircioiu et al., 2019, Section 3.3.5).

## Sources

- C. Mircioiu, V. Voicu, V. Anuta, A. Tudose, C. Celia, D. Paolino, M. Fresta, R. Sandulovici and I. Mircioiu, "Mathematical Modeling of Release Kinetics from Supramolecular Drug Delivery Systems", Pharmaceutics 11(3), 140 (2019), <https://doi.org/10.3390/pharmaceutics11030140>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC6471682/>: Section 2.5.1 Eqs. (16)–(17) and Appendix A, Eqs. (A1)–(A18)
