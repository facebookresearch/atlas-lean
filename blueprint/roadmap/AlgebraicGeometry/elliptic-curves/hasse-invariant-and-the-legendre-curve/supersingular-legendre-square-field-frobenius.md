# Frobenius of a supersingular Legendre curve over the square field

Let $p$ be an odd prime and let $\lambda\in\overline{\mathbb F}_p\setminus\{0,1\}$.
If the Legendre elliptic curve $E_\lambda:y^2=x(x-1)(x-\lambda)$ is
supersingular, then $\lambda\in\mathbb F_{p^2}$. On this very model over
$\mathbb F_{p^2}$, the $p^2$-power Frobenius is multiplication by
$s=(-1)^{(p-1)/2}p$. For $n=|s-1|$ one has

$$
E_\lambda(\mathbb F_{p^2})=E_\lambda[n](\overline{\mathbb F}_p)
\cong (\mathbb Z/n\mathbb Z)^2 .
$$

Here $E_\lambda[n](\overline{\mathbb F}_p)$ is the group of geometric points
killed by $[n]$; the equality means that every such point is rational over
$\mathbb F_{p^2}$.

## Proof sketch

The multiplication-by-$p$ isogeny has degree $p^2$ and, by supersingularity,
its geometric kernel is trivial. Its separable degree is therefore one.
Factor it as relative $p^2$-power Frobenius followed by an isomorphism
$E_{\lambda^{p^2}}\to E_\lambda$. Multiplication by the odd integer $p$
fixes the geometric $2$-torsion pointwise. The isomorphism thus sends the
ordered abscissae $0,1,\lambda^{p^2}$ to $0,1,\lambda$. A pointed
Weierstrass isomorphism acts on the abscissa by an affine transformation;
fixing $0$ and $1$ makes it the identity. This gives $\lambda^{p^2}=\lambda$.

Now the isomorphism is an automorphism with unchanged abscissa. Since the
curve has equation $y^2=x(x-1)(x-\lambda)$ and $p$ is odd, the isomorphism
has ordinate $y$ or $-y$ (the two automorphisms over the rational function
field in $x$). Hence Frobenius is $[t]$ for $t=p$ or $t=-p$. Proposition 2.2
of Auer–Top gives $|E_\lambda(\mathbb F_{p^2})|=(s-1)^2$ for the Legendre
model itself. The fixed points of $[t]$ are the kernel of $[t-1]$, which
has $(t-1)^2$ points since $p\nmid t-1$. The two possible sizes are
unequal, so $t=s$. The fixed-point identity and the geometric torsion
structure give the displayed result.

## Depends on

- [Legendre curve](legendre-curve.md)
- [Supersingular elliptic curves](../supersingular-elliptic-curves/is-supersingular.md)
- [Frobenius factorization of an isogeny](../isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md)
- [Geometric torsion points](../galois-action-on-torsion-points/torsion-pts.md)

## Proof depends on

- [Multiplication by an integer has degree its square](../isogenies-of-elliptic-curves/degree-of-multiplication-by-m.md)
- [The kernel of an isogeny has order its separable degree](../isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)
- [The Legendre parameter under a change of variables](../legendre-modulus-of-a-weierstrass-curve/legendre-lambda-variable-change.md)
- [Structure of prime-power torsion](../isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md)

## Sources

- Roland Auer and Jaap Top, *Legendre elliptic curves over finite fields*, J. Number Theory 95 (2002), 303–312, [DOI](https://doi.org/10.1006/jnth.2001.2760); [author copy v1](https://arxiv.org/pdf/math/0106273v1), Proposition 2.2 and the first paragraph of the proof of Theorem 1.1, author pp. 3–4. For descent, the relative Frobenius factorization in that proof can be applied before choosing a square-field model, by retaining the three labeled $2$-torsion points.
