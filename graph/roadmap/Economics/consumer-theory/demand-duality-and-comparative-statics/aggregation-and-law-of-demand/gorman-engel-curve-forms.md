# Gorman's classification of Engel curve families

In utility-derived Gorman-form demand systems the income functions cannot be arbitrary: written as budget shares, they span logarithmic polynomials, power functions or trigonometric functions of log income, each of restricted form.

**Setting.** Fix $n\ge3$ goods and an open interval $M\subseteq(0,\infty)$. Consider a utility-generated demand system in budget-share Gorman form

$$
w_i(p,m)=\frac{p_ix_i(p,m)}{m}=\sum_{k=1}^{K}c_{ik}(p)\,g_k(m),\qquad i=1,\dots,n,
$$

with $C^2$ price and income functions, the $g_k$ linearly independent and the matrix $(c_{ik})$ of full column rank on an open set of prices. By Gorman's rank-three theorem $K\le3$.

**Theorem (Gorman 1981).** Up to an invertible linear recombination of the $g_k$, the span of $\{g_1,\dots,g_K\}$ on $M$ is contained in one of the following families, for a constant $\theta\ne0$:

1. logarithmic polynomials $\operatorname{span}\{1,\log m,(\log m)^2\}$;
2. power functions $\operatorname{span}\{1,m^{\theta},m^{-\theta}\}$ or $\operatorname{span}\{1,m^{\theta},m^{2\theta}\}$, subject to the restrictions of the source;
3. trigonometric functions $\operatorname{span}\{1,\sin(\theta\log m),\cos(\theta\log m)\}$.

Families 1 and 2 include the AIDS, QUAIDS and PIGL systems as special cases.

## Depends on

- [Gorman's rank-three theorem](gorman-rank-three-theorem.md)
- [Rank of a demand system](demand-system-rank.md)

## Proof depends on

- [Gorman's rank-three theorem](gorman-rank-three-theorem.md)

## Expansion

- Start from the rank bound and reduce to independent income functions.
- Insert the share form into Slutsky symmetry; separation of variables gives a linear system of ordinary differential equations in log income satisfied by the span of the income functions.
- Classify the solution spaces of that system by the roots of its characteristic polynomial: repeated roots give logarithmic polynomials, real roots give powers and complex roots give trigonometric functions.

## Sources

- [Gorman (1981), Some Engel curves, in Essays in the Theory and Measurement of Consumer Behaviour, Cambridge University Press](https://doi.org/10.1017/cbo9780511984082.003)
