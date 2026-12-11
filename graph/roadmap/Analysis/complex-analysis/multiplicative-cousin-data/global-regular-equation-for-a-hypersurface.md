# Multiplicative Cousin solvability gives one regular holomorphic equation for a hypersurface

Let $U\subseteq\mathbb C^n$ be a domain on which the multiplicative Cousin problem is solvable. Suppose $M\subseteq U$ is a complex hypersurface: near every point of $U$ it is the zero set of a local holomorphic equation, with nonzero differential along $M$. Then there is a holomorphic $F:U\to\mathbb C$ with $F^{-1}(0)=M$ and $dF_x\ne0$ for all $x\in M$. This is a global defining function for the given smooth hypersurface; the statement imposes no differential condition away from $M$.

## Depends on

- [Multiplicative Cousin data and holomorphic splittings](multiplicative-difference-data.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)
- [Holomorphic Germs At](../several-complex-variables/rings-of-convergent-power-series/holomorphic-germs-at.md)

## Proof depends on

- [Weierstrass preparation theorem](../several-complex-variables/weierstrass-preparation.md): near a point of $M$, choose a common transverse direction for two regular local equations $g_i,g_j$. In that coordinate their prepared polynomials have degree one and define the same graph; the quotient extends across $M$ as a unit. Away from $M$ the quotient is already holomorphic and nonzero.
- [Is Unit iff eval At Zero ne zero](../several-complex-variables/rings-of-convergent-power-series/is-unit-iff-eval-at-zero-ne-zero.md): the overlap ratios are thus nowhere zero, and the ratio identities give the multiplicative data. Take a splitting $g_i/g_j=a_i/a_j$. The functions $g_i/a_i$ agree and glue to $F$; at a point of $M$, $dF=dg_i/a_i$ is nonzero.

## Expansion

Attach the comparison of the two local regular defining equations on their common zero set in Exercise 4.6.4, p. 155, as used in Proposition 4.6.8.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.6, discussion after Definition 4.6.7 on p. 154 and Proposition 4.6.8 with its construction on p. 155; Exercise 4.6.4 is the overlap-unit step.
