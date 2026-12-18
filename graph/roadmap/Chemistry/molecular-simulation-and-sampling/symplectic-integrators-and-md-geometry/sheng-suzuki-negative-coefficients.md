# Sheng-Suzuki Theorem on Negative Splitting Coefficients

Every real splitting $\prod_i e^{a_i hA}e^{b_i hB}$ that approximates $e^{h(A+B)}$ to order at least three for non-commuting $A,B$ has at least one negative $a_i$ and at least one negative $b_i$.

Let $A,B$ be non-commuting indeterminates and let $\mathbb{R}\langle\langle A,B\rangle\rangle$ be the algebra of formal power series in them. Let $s\ge 1$ and $a_1,\dots,a_s,b_1,\dots,b_s\in\mathbb{R}$. Say that the splitting has order $p$ if, with $h$ a commuting scalar indeterminate,

$$
e^{a_1hA}e^{b_1hB}e^{a_2hA}e^{b_2hB}\cdots e^{a_shA}e^{b_shB}=e^{h(A+B)}+O(h^{p+1})
$$

in $\mathbb{R}\langle\langle A,B\rangle\rangle[[h]]$, that is, all coefficients of words of length at most $p$ agree. Equivalently, the identity holds with $O(h^{p+1})$ for every pair of real square matrices $A,B$ of every size.

Theorem. If the splitting has order $p\ge 3$, then $a_i<0$ for some $i$ and $b_j<0$ for some $j$. Leading or trailing zero coefficients are allowed and do not change the conclusion.

## Context

The theorem explains why fourth-order splittings for molecular dynamics, imaginary-time path integrals and diffusion Monte Carlo must take backward substeps, which is harmless for reversible flows but problematic for irreversible semigroups such as heat kernels. The assumption that $A$ and $B$ do not commute is essential: for commuting operators any coefficients with $\sum a_i=\sum b_i=1$ work.

## Depends on

None.

## Proof depends on

None.

## Expansion

By Chen's theorem the product of exponentials equals the signature series of the staircase path in $\mathbb{R}^2$ with increments $(a_1,0),(0,b_1),\dots,(a_s,0),(0,b_s)$, while $e^{A+B}$ is the signature of the diagonal segment from $(0,0)$ to $(1,1)$; order $p$ means the two signatures agree in all levels up to $p$. The integral $\int (x-y)^2\,dy$ along a path from the origin is a fixed linear combination of level-three iterated integrals, so for an order-three splitting it equals its value $0$ on the diagonal. On the staircase the $y$-moves occur at constant abscissa $X_i=a_1+\dots+a_i$, so the integral equals $\sum_i\int_{Y_{i-1}}^{Y_i}(X_i-y)^2\,dy$ with $Y_i=b_1+\dots+b_i$, and if every $b_i\ge 0$ this is strictly positive because $\sum b_i=1$ forces some $b_i>0$; hence some $b_j<0$, and the symmetric integral $\int (x-y)^2\,dx$ forces some $a_i<0$. Needed sub-lemmas are Chen's identity for products of exponentials in the free algebra, the expression of polynomial path integrals through iterated integrals and shuffles, and the equivalence of the free-algebra and all-matrix formulations.

## Sources

- Q. Sheng, Solving linear partial differential equations by exponential splitting, IMA J. Numer. Anal. 9 (1989) 199-212. [doi:10.1093/imanum/9.2.199](https://doi.org/10.1093/imanum/9.2.199)
- M. Suzuki, General theory of fractal path integrals with applications to many-body theories and statistical physics, J. Math. Phys. 32 (1991) 400-407. [doi:10.1063/1.529425](https://doi.org/10.1063/1.529425)
- D. Goldman, T. J. Kaper, Nth-order operator splitting schemes and nonreversible systems, SIAM J. Numer. Anal. 33 (1996) 349-367. [doi:10.1137/0733018](https://doi.org/10.1137/0733018)
- S. Blanes, F. Casas, On the necessity of negative coefficients for operator splitting schemes of order higher than two, Appl. Numer. Math. 54 (2005) 23-37. [doi:10.1016/j.apnum.2004.10.005](https://doi.org/10.1016/j.apnum.2004.10.005)
