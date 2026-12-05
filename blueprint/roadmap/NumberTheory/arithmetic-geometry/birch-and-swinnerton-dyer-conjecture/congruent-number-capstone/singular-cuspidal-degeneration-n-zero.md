# Singular cuspidal degeneration y^2 = x^3 and failure of the BSD framework

Setting $n = 0$ in $y^2 = x^3 - n^2 x$ gives the singular cuspidal cubic $E_0 \colon y^2 = x^3$ with $\Delta(E_0) = 0$; the chord-and-tangent law fails at the cusp $(0, 0)$, and its nonsingular locus $E_0^{\mathrm{ns}}(\mathbb{Q}) \cong (\mathbb{Q}, +)$ is not finitely generated, destroying Mordell–Weil and BSD.

Consider the degenerate specialization $n = 0$ of the congruent-number family $E_n \colon y^2 = x^3 - n^2 x$, namely the projective plane cubic $E_0 \colon Y^2 Z = X^3$ over $\mathbb{Q}$ (affine equation $y^2 = x^3$, distinguished point at infinity $O = (0 : 1 : 0)$). Then:

1. the discriminant is $\Delta(E_0) = 0$, and $S = (0, 0)$ is the unique singular point (a cusp) of $E_0$;
2. the chord-and-tangent composition fails to define a group law on the full set $E_0(\mathbb{Q})$ (every line through $S$ meets $E_0$ with multiplicity at least $2$ at $S$);
3. on the nonsingular locus $E_0^{\mathrm{ns}}(\mathbb{Q})$ obtained by deleting $(0, 0)$ from $E_0(\mathbb{Q})$, the chord-and-tangent law defines an abelian group isomorphic to the additive group $(\mathbb{Q}, +)$ via

$$
\varphi \colon E_0^{\mathrm{ns}}(\mathbb{Q}) \xrightarrow{\;\sim\;} (\mathbb{Q}, +), \qquad \varphi(O) = 0, \quad \varphi(x, y) = \frac{x}{y},
$$

with inverse $\varphi^{-1}(0) = O$ and $\varphi^{-1}(t) = (t^{-2}, t^{-3})$ for $t \in \mathbb{Q}^\times$;
4. because $(\mathbb{Q}, +)$ is not finitely generated, the Mordell–Weil theorem fails for $E_0^{\mathrm{ns}}(\mathbb{Q})$, and the nonsingularity hypothesis $\Delta \ne 0$ is necessary for the elliptic-curve group law, canonical height regulator, minimal-model reduction, Hasse–Weil Euler product, and Birch and Swinnerton-Dyer framework.

## Proof sketch

For $F(x, y) = y^2 - x^3$, the partial derivatives $\partial_x F = -3x^2$ and $\partial_y F = 2y$ vanish simultaneously on $E_0$ precisely at $(0, 0)$, confirming that $(0, 0)$ is the unique singular point and that $\Delta(E_0) = 0$. On $E_0^{\mathrm{ns}}(\mathbb{Q})$, any point $(x, y) \ne O$ has $y \ne 0$ (since $y = 0$ forces $x = 0$), so $t = x/y \in \mathbb{Q}^\times$ is well defined and satisfies $x = t^{-2}$, $y = t^{-3}$, giving a bijection with $\mathbb{Q}$. Three nonzero parameters $t_1, t_2, t_3 \in \mathbb{Q}^\times$ give collinear points $(t_i^{-2}, t_i^{-3})$ if and only if the Vandermonde-type determinant vanishes, which factors as

$$
\det \begin{pmatrix} t_1^{-2} & t_1^{-3} & 1 \\ t_2^{-2} & t_2^{-3} & 1 \\ t_3^{-2} & t_3^{-3} & 1 \end{pmatrix} = -\frac{(t_1 - t_2)(t_2 - t_3)(t_3 - t_1)(t_1 + t_2 + t_3)}{(t_1 t_2 t_3)^3} = 0.
$$

Thus three distinct nonsingular points are collinear if and only if $t_1 + t_2 + t_3 = 0$, and tangent lines give the same condition with multiplicity; since negation $(x, y) \mapsto (x, -y)$ sends $t \mapsto -t$, $\varphi$ is a group isomorphism $E_0^{\mathrm{ns}}(\mathbb{Q}) \cong (\mathbb{Q}, +)$. Finally, $(\mathbb{Q}, +)$ is not finitely generated because every finitely generated subgroup of $\mathbb{Q}$ is contained in $\frac{1}{M}\mathbb{Z}$ for a common denominator $M \ge 1$, whereas $\mathbb{Q}$ has arbitrarily large prime denominators.

## Depends on

- [A positive integer n is congruent iff the curve y^2 = x^3 − n^2 x has a rational point with y ≠ 0](../../../../AlgebraicGeometry/elliptic-curves/congruent-number-elliptic-curve.md), for the congruent-number family $y^2 = x^3 - n^2 x$
- [Mordell Weil](../../../../AlgebraicGeometry/not-yet-classified/mordell-weil.md), contrasting finite generation of nonsingular elliptic curves with $E_0^{\mathrm{ns}}(\mathbb{Q})$
- [Strong Birch and Swinnerton-Dyer conjecture](../invariants-and-conjecture/strong-bsd-conjecture.md), highlighting the nonsingularity prerequisite of the BSD framework
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md), for the additive group structure $(\mathbb{Q}, +)$

## Proof depends on

- [A positive integer n is congruent iff the curve y^2 = x^3 − n^2 x has a rational point with y ≠ 0](../../../../AlgebraicGeometry/elliptic-curves/congruent-number-elliptic-curve.md), for the congruent-number family $y^2 = x^3 - n^2 x$ and its discriminant $\Delta(E_n) = 64n^6$, which vanishes at $n = 0$
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md), for the group isomorphism to $(\mathbb{Q}, +)$

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter III, §2, Proposition III.2.5, pp. 56–59.
