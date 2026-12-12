# Transfer of expansions at several dominant singularities

Let $F$ be holomorphic on $|z|<\rho$, where $0<\rho<\infty$, and suppose that its singularities on $|z|=\rho$ are the distinct points $\xi_1,\ldots,\xi_q$, with $q\ge1$. Suppose $F$ is star-continuable through those points on the indented disc $U=\bigcap_{j=1}^q\xi_jD$ for one Delta domain $D$ at $1$.

For each $j$, let $A_j$ be a finite complex linear combination of the models $M_{a,b}$. Take one common remainder model $M_{u,v}$. Write $\mathcal E$ for either $O$ or $o$, consistently at every singularity and in the conclusion. Assume

$$
F(z)-A_j(z/\xi_j)=\mathcal E\bigl(M_{u,v}(z/\xi_j)\bigr)
\qquad(z\longrightarrow\xi_j,\ z\in U)
$$

for every $j$. Then the ordinary Taylor coefficients at zero satisfy

$$
[z^n]F(z)=\sum_{j=1}^q\xi_j^{-n}[w^n]A_j(w)
+\mathcal E\bigl(\rho^{-n}n^{\operatorname{Re}u-1}(\log n)^{\operatorname{Re}v}\bigr)
\qquad(n\longrightarrow\infty).
$$

All errors are measured in modulus. Each factor $\xi_j^{-n}$ retains both phase and magnitude. The conclusion is a sum with a remainder estimate, not a ratio equivalent when different singular contributions cancel.

## Depends on

- [Star-continuability at finitely many dominant singularities](star-continuability-at-dominant-singularities.md)
- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [Composite contour for finitely many dominant singularities](composite-contour-for-dominant-singularities.md)
- [Local contribution from one dominant singularity](local-dominant-singularity-contribution.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.5, Theorem VI.5 and the little-o variant immediately after it, pp. 398–399](https://ac.cs.princeton.edu/home/AC.pdf).
