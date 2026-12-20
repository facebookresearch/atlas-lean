# A Schwarz bound from several prescribed zeros

Let $f:\mathbb D\to\mathbb D$ be holomorphic, where $\mathbb D=\{z\in\mathbb C:|z|<1\}$. Suppose $a_1,\ldots,a_n$ are distinct points of $\mathbb D$ at which $f$ vanishes. For every $z\in\mathbb D$,

$$|f(z)|\le \prod_{j=1}^n\left|\frac{z-a_j}{1-\overline{a_j}z}\right|.$$

The listed zeros need not be all the zeros of $f$. A zero at the origin contributes the factor $|z|$. No boundary values of $f$ are required.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md): all points and inequalities are in the open unit disc.
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): each prescribed zero is an ordinary zero of a complex-differentiable function; distinct points are listed once.
- [Blaschke factors](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md): for $a\ne0$ the normalized Blaschke factor differs from $\phi_a(z)=(z-a)/(1-\bar a z)$ by a constant of modulus one. Here the formula for $\phi_a$ also gives $\phi_0(z)=z$.

## Proof depends on

- [Automorphisms of the open unit disc](../unit-disc-automorphisms.md): $\phi_a$ maps the disc biholomorphically to itself and takes $a$ to zero. Its denominator never vanishes on the disc. To remove a zero $a$ from a holomorphic $H$ with $|H|\le1$, first move that zero to the origin.
- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](schwarz-lemma.md): for each $0<s<1$, the map $sH\circ\phi_a^{-1}$ takes values in the open disc and fixes zero. Schwarz’s lemma at $\phi_a(z)$ gives $s|H(z)|\le |\phi_a(z)|$. Let $s$ increase to one. The scaling matters because after a division the new function is known to take values only in the **closed** disc.
- [The divided differences of a holomorphic function are holomorphic](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-iterate-dslope.md): since $H(a)=0$, the quotient $H(z)/(z-a)$ extends holomorphically at $a$ with value $H^{\prime}(a)$. Multiplying by $1-\bar a z$ gives a holomorphic extension of $H/\phi_a$. The single-zero estimate bounds its modulus by one off $a$ and hence at $a$ by continuity. It still vanishes at all the other listed zeros, because $\phi_a$ is nonzero there. Repeat for the $n$ points: $f$ is the product of their factors times a holomorphic function bounded by one. Taking moduli gives the claim.

## Related topics

- [Schwarz–Pick lemma](schwarz-pick.md): the two-point inequality compares two function values. Taking one of them to be zero gives a single factor, not the simultaneous product for all prescribed zeros.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=90), v1.10 (November 5, 2026), §3.5. The product bound is posed as an exercise in Exercise 3.5.9, p. 90. Schwarz’s lemma is Lemma 3.5.1, pp. 86–87, and the disc automorphisms used to move the individual zeros are described in Proposition 3.5.2, p. 88.
