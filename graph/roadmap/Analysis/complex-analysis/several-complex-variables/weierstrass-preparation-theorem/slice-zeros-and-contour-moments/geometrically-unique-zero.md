# A geometrically unique zero varies holomorphically

Let $U'\subseteq\mathbb C^{n-1}$ and $D\subseteq\mathbb C$ be domains and $f:U'\times D\to\mathbb C$ holomorphic. Suppose for every $z'\in U'$ there is exactly one distinct zero $\alpha(z')$ of $w\mapsto f(z',w)$ in $D$. Then $\alpha:U'\to D$ is holomorphic. No simplicity assumption is imposed on the zero of any slice.

## Depends on

- [Geometrically distinct zeros on a vertical slice](zeros-on-a-vertical-slice.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Weierstrass preparation theorem](../../weierstrass-preparation.md): near a chosen zero the slice is a nonvanishing factor times a monic polynomial of degree $k$ with holomorphic coefficients.
- [Root bound](../../analytic-nullstellensatz/eventually-norm-lt-of-eval-spec-at-eq-ze.md): after translation and shrinking, all roots of this polynomial lie in the chosen vertical neighborhood inside $D$.
- [Is Weierstrass Polynomial](../is-weierstrass-polynomial.md): with just one root, the polynomial is $(w-\alpha)^k$ in translated coordinates; its coefficient of degree $k-1$ is $-k\alpha$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.3, Proposition 6.3.1, p. 176 and its proof on p. 177.
