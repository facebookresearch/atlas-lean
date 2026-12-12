# Transfer function of a scalar constant-coefficient ODE

Consider an equation $a_n y^{(n)}+\cdots+a_1 y'+a_0 y=g$ on $t\geq 0$, of order $n\geq 1$ with constant coefficients and $a_n\ne 0$. Take zero initial data: $y^{(j)}(0)=0$ for $0\leq j<n$, with $y^{(0)}=y$. Write $G$ and $Y$ for the one-sided Laplace transforms of the input $g$ and the output $y$.

Write the transformed equation as $P(s)Y(s)=G(s)$. The **transfer function** of the equation is $H(s)=1/P(s)$, defined wherever $P(s)\ne 0$. For a given input, $Y(s)=H(s)G(s)$ where the transformed equation holds and $P(s)\ne 0$; there $H(s)=Y(s)/G(s)$ if $G(s)\ne 0$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [The one-sided Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md)
- [Convergence of the Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-convergent.md): the absolute-convergence convention for the linked integral.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., v6.11 (18 May 2026), §0.3, (2), p. 18, specialized to constant coefficients; §6.2.4, p. 304, before Example 6.2.3, for the zero-initial-data transfer function and input–output identity. The page distinguishes the domain of the rational reciprocal from the common domain of the transforms and requires a nonzero denominator when taking their ratio.
