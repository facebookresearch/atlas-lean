# Normalized Riemann maps for a strip, a quadrant and a half-disc

For a domain $U$ with marked point $p$, normalize its Riemann map $F:U\to\mathbb D$, a holomorphic bijection onto the open unit disc with holomorphic inverse, by $F(p)=0$ and $F'(p)>0$ real. Put $C(w)=(w-i)/(w+i)$, $S(z)=(1+z)/(1-z)$ and $a=(1+i)/\sqrt2$. The normalized maps for the following three domains are:

- **Horizontal strip** $|\operatorname{Im}z|<1$, marked at $0$: $F(z)=(e^{\pi z/2}-1)/(e^{\pi z/2}+1)$.
- **First quadrant** $\operatorname{Re}z>0$, $\operatorname{Im}z>0$, marked at $a$: $F(z)=a\,C(z^2)$.
- **Upper half-disc** $|z|<1$, $\operatorname{Im}z>0$, marked at $b=(\sqrt2-1)i$: $F(z)=C(S(z)^2)$.

## Depends on

- [Open unit disc](unit-disk.md)
- [Biholomorphic maps between open sets of the plane](is-biholomorphic-on.md)

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): holomorphic inverses of the exponential and of squaring.
- [Inverse of a Möbius transformation](../../mobius-transformations/inverse-of-a-mobius-transformation.md): the Möbius maps used and their inverses.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the derivative in the strip case.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the derivatives at the marked points.
- [Automorphisms of the open unit disc](../unit-disc-automorphisms.md): uniqueness of the normalized map.

## Expansion

A good expansion links:

- A page stating that $C$ is a biholomorphism of the upper half-plane onto $\mathbb D$ (the Cayley map of Lebl, Example 1.4.1, p. 24), next to [A Möbius map from the unit disk onto the upper half-plane](../bij-on-cayley-ball-upper-half-plane.md).
- A page stating that $w\mapsto(w-1)/(w+1)$ is a biholomorphism of the right half-plane onto $\mathbb D$ with inverse $S$, and that $S$ maps the upper half-disc biholomorphically onto the first quadrant.
- A page stating that $z\mapsto e^{\pi z/2}$ is a biholomorphism of the strip $|\operatorname{Im}z|<1$ onto the right half-plane.
- A page stating that $z\mapsto z^2$ is a biholomorphism of the first quadrant onto the upper half-plane.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=158), v1.10 (November 5, 2026), §6.3. The three domains and their base points are those of Exercise 6.3.2(a)–(c), printed p. 158, which poses the computation without printing an answer. For the Cayley convention see Example 1.4.1, p. 24; for the normalization see Theorem 6.3.1 and Figure 6.1, p. 156. The main result is derived here.
