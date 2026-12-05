# Eighth powers of negative supersingular Legendre parameters

Let $p$ be an odd prime and let $K=\mathbb F_{p^2}$. If
$\lambda\in K\setminus\{0,1\}$ and $E_\lambda$ is supersingular, then
$-\lambda\in(K^\times)^8$. Equivalently, for the monic Legendre Hasse
polynomial $H_p$, one has

$$
H_p(-X)\mid X^{(p^2-1)/8}-1\quad\text{in }\mathbb F_p[X].
$$

## Proof sketch

Put $s=(-1)^{(p-1)/2}p$ and $n=|s-1|$. The square-field point group is
$(\mathbb Z/n\mathbb Z)^2$, and $4\mid n$. Thus $(0,0)$ is twice a rational
point. The split-cubic halving criterion says that a nonzero $2$-torsion
point is twice a rational point precisely when the two differences of its
abscissa from the other roots are squares. Applied at $0$, this gives that
$-\lambda$, hence also $\lambda$, is a square in $K$.

Choose $t,i\in K$ with $t^2=\lambda$ and $i^2=-1$. Quotienting by
$\langle(0,0)\rangle$ gives the model $y^2=x(x+(t+1)^2)(x+(t-1)^2)$:
for $a=-(1+\lambda)$ and $b=\lambda$, the quotient map is given on
$x\ne0$ by $(x+a+b/x,\,y(1-b/x^2))$. Rescale it using the square
$-(t-1)^2$ to obtain the Legendre parameter
$\mu=((t+1)/(t-1))^2$. The isogenous curve, and also its Legendre model at
$1-\mu$ (change variables using $i$), are supersingular. It follows that
$1-\mu=(2i/(t-1))^2t$ is a square. Thus $t$ is a square; in particular
$\lambda$ is a fourth power for every supersingular parameter. Apply this
fourth-power assertion to $1-\mu$: since $(1+i)^4=-4$, it shows that
$t/(t-1)^2$ is a fourth power.

The point $P=(t,i(\lambda-t))$ doubles to $(0,0)$ by the tangent formula and
has order $4$. In the split-cubic Kummer map, the classes of its differences
$t,t-1,t-\lambda$ are all trivial exactly when $t-1$ is a square: $t$ and
$-1$ are squares and $t-\lambda=-t(t-1)$. The kernel of this map is
$2E_\lambda(K)$. By the point-group structure, $P$ belongs to this kernel
exactly when $8\mid n$. Because $t/(t-1)^2$ is a fourth power and $-1$ is a
square, $t-1$ is a square exactly when $t$ is a fourth power. Since $-1$
is a fourth power in $K$, this last condition is equivalent to $\lambda$
being an eighth power. Finally, $8\mid n$ is equivalent to
$16\mid p^2-1$, hence to $-1$ being an eighth power in the cyclic group
$K^\times$. Thus $\lambda$ and $-1$ represent the same class in
$(K^\times)^4/(K^\times)^8$, which has order two, and their product is an
eighth power.

The roots of $H_p(-X)$ are simple and are the negatives of exactly these
parameters. In $K^\times$ the eighth powers are precisely the roots of
$X^{(p^2-1)/8}-1$. Divisibility descends to $\mathbb F_p[X]$ by polynomial
remainder. Conversely the divisibility puts every negative parameter in
that eighth-power subgroup.

## Depends on

- [Legendre curve](legendre-curve.md)
- [Supersingular elliptic curves](../supersingular-elliptic-curves/is-supersingular.md)
- [The binomial formula for the Legendre Hasse coefficient](legendre-hasse-coefficient-binomial-formula.md)

## Proof depends on

- [Frobenius of a supersingular Legendre curve over the square field](supersingular-legendre-square-field-frobenius.md)
- [The Legendre Hasse polynomial splits over the square field](legendre-hasse-polynomial-split-square-field.md)
- [Supersingularity is an isogeny invariant](../isogenies-of-elliptic-curves/supersingularity-is-an-isogeny-invariant.md)
- [Separable isogeny with prescribed kernel](../isogenies-of-elliptic-curves/separable-isogeny-with-prescribed-kernel.md)
- [Kernel of the Kummer map](../the-kummer-map-of-an-elliptic-curve/ker-kummer-map.md)

## Sources

- Roland Auer and Jaap Top, *Legendre elliptic curves over finite fields*, J. Number Theory 95 (2002), 303–312, [DOI](https://doi.org/10.1006/jnth.2001.2760); [author copy v1](https://arxiv.org/pdf/math/0106273v1), Lemma 2.1 and Proposition 3.1 with its proof and following divisibility statement, author pp. 2 and 5–6. The halving step uses Lemma 2.1 at $(0,0)$ and does not require the exclusions of Proposition 2.1.
