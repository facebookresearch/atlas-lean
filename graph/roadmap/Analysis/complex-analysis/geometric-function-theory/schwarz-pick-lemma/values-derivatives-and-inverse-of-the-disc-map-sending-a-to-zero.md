# Values, derivatives and inverse of the disc map sending a point to zero

Write $\mathbb D=\{z\in\mathbb C:|z|<1\}$. For $a\in\mathbb D$, set

$$\phi_a(z)=\frac{z-a}{1-\bar a z}\qquad (|z|\le 1).$$

This map takes the unit circle onto itself. On $\mathbb D$ it is a biholomorphism onto $\mathbb D$ with inverse $\phi_{-a}$. Its values and complex derivatives at $0$ and $a$ are

$$\phi_a(0)=-a,\qquad \phi_a(a)=0,\qquad \phi_a'(0)=1-|a|^2,\qquad \phi_a'(a)=\frac{1}{1-|a|^2}.$$

In particular $\phi_0$ is the identity.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md): the unit circle is the boundary of this disc.
- [Biholomorphic maps between open sets of the plane](../riemann-mapping-theorem/is-biholomorphic-on.md): the inverse on the open disc must also be holomorphic.
- [Complex derivative at a point](../../cauchy-theory/cauchy-riemann-equations/complex-derivative.md): both derivative values refer to variation in the argument, with the parameter fixed.

## Proof depends on

- [Automorphisms of the open unit disc](../unit-disc-automorphisms.md): the modulus identity $|1-\bar a z|^2-|z-a|^2=(1-|a|^2)(1-|z|^2)$ distinguishes the interior from the circle. The denominator never vanishes for $|z|\le1$. Substitution gives $\phi_{-a}(\phi_a(z))=z$; replacing $a$ by $-a$ gives the reverse composition, hence surjectivity on both sets.
- [Complex derivative at a point](../../cauchy-theory/cauchy-riemann-equations/complex-derivative.md): for $w\ne z$, the difference quotient is $(1-|a|^2)/((1-\bar a w)(1-\bar a z))$. Taking $w\to z$ in the open disc and evaluating at $0$ and $a$ gives the two derivatives.

## Related topics

- [Schwarz–Pick lemma, derivative form](norm-deriv-div-one-sub-sq-le-of-maps-to.md): the two derivative values describe how the normalization changes the scale at the origin and at the chosen point.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=88), v1.10 (November 5, 2026), §3.5.2, defining formula and Proposition 3.5.2(i)–(iii), printed p. 88. Its proof is posed as Exercise 3.5.4 on the same page.
