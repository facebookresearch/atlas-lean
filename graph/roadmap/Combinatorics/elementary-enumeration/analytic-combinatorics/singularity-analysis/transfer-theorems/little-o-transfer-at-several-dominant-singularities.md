# Little-o transfer at several dominant singularities

Let $0<\rho<\infty$, let $q\ge1$, and let $F$ be star-continuable through $\xi_1,\ldots,\xi_q$ on

$$
U=\bigcap_{j=1}^q\xi_jD_{R,\theta}.
$$

For each $j$, let $A_j$ be a finite complex linear combination of the models $M_{a,b}$. Take one common remainder model $M_{u,v}$, and assume

$$
F(z)-A_j(z/\xi_j)=o\bigl(M_{u,v}(z/\xi_j)\bigr)
\qquad(z\longrightarrow\xi_j,\ z\in U)
$$

for every $j$. Then the ordinary Taylor coefficients at zero satisfy

$$
[z^n]F(z)=\sum_{j=1}^q\xi_j^{-n}[w^n]A_j(w)
+o\bigl(\rho^{-n}n^{\operatorname{Re}u-1}(\log n)^{\operatorname{Re}v}\bigr)
\qquad(n\longrightarrow\infty).
$$

All errors are measured in modulus. Each factor $\xi_j^{-n}$ retains both phase and magnitude. The conclusion is a sum with a remainder estimate, not a ratio equivalent when different singular contributions cancel.

## Expansion

A good expansion supplies a settling source for the local little-o estimate on each singular loop, which is needed to derive the theorem through the composite contour.

## Depends on

- [Star-continuability at finitely many dominant singularities](star-continuability-at-dominant-singularities.md)
- [Algebraic and logarithmic model functions](algebraic-logarithmic-models.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [Composite contour for finitely many dominant singularities](composite-contour-for-dominant-singularities.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.5, Theorem VI.5 and the sentence “Furthermore, a similar statement holds with o-error terms replacing Os”, p. 398](https://ac.cs.princeton.edu/home/AC.pdf).
