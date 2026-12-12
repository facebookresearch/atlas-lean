# Normalized Riemann maps for a strip, a quadrant and a half-disc

For a domain $U$ with marked point $p$, normalize its Riemann map $F:U\to\mathbb D$ by $F(p)=0$ and $F'(p)>0$ real. Put $C(w)=(w-i)/(w+i)$, $S(z)=(1+z)/(1-z)$ and $a=(1+i)/\sqrt2$. The normalized maps for the following three domains are:

- **Horizontal strip** $|\operatorname{Im}z|<1$, marked at $0$: $F(z)=(e^{\pi z/2}-1)/(e^{\pi z/2}+1)$.
- **First quadrant** $\operatorname{Re}z>0$, $\operatorname{Im}z>0$, marked at $a$: $F(z)=a\,C(z^2)$.
- **Upper half-disc** $|z|<1$, $\operatorname{Im}z>0$, marked at $b=(\sqrt2-1)i$: $F(z)=C(S(z)^2)$.

## Depends on

- [Open unit disc](unit-disk.md): the target in each case is the open unit disc.
- [Biholomorphic maps between open sets of the plane](is-biholomorphic-on.md): a Riemann map is a holomorphic bijection to this target with holomorphic inverse.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md): the exponential $E(z)=e^{\pi z/2}$ bijects the strip with the right half-plane, with inverse $(2/\pi)\operatorname{Log} w$: its arguments lie between $-\pi/2$ and $\pi/2$. Squaring bijects the first quadrant with the upper half-plane; its inverse there is $e^{\operatorname{Log}(w)/2}$. Both inverses are holomorphic on the stated half-planes.
- [Inverse of a Möbius transformation](../../mobius-transformations/inverse-of-a-mobius-transformation.md): the map $D(w)=(w-1)/(w+1)$ bijects the right half-plane with the disc: $|w-1|<|w+1|$ precisely when $\operatorname{Re}w>0$, and its inverse is $S$. Similarly $C(w)=D(-iw)$ bijects the upper half-plane with the disc. In the half-disc case $S$ takes the upper half-disc onto the first quadrant: it maps the disc onto the right half-plane and $\operatorname{Im}S(z)=2\operatorname{Im}z/|1-z|^2$. These bijections give the three displayed maps; multiplication by $a$ is a rotation.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): in the strip case $E(0)=1$, so $D(E(0))=0$, and differentiating gives $F'(0)=\pi/4$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): in the quadrant $a^2=i$, $C(i)=0$ and $C'(i)=-i/2$, so $F'(a)=a(-i/2)2a=1$. In the upper half-disc, $S(b)=a$, so $F(b)=0$. Since $S'(z)/S(z)=2/(1-z^2)$ there, $F'(b)=(-i/2)\,2a^2\,2/(1-b^2)=2/(1+(\sqrt2-1)^2)>0$.
- [Riemann mapping theorem](riemann-mapping-normalized.md): the three domains are convex proper open subsets of the plane and hence simply connected. The zero value and positive real derivative now give uniqueness on each one.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=158), v1.10 (November 5, 2026), §6.3. The three computations are posed as an exercise in Exercise 6.3.2(a)–(c), printed p. 158. The formulas above verify the exercise with its specified base points and derivative normalization. For the Cayley convention see Example 1.4.1, p. 24; for the normalization see Theorem 6.3.1 and Figure 6.1, p. 156.
