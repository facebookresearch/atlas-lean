# The second Vénéreau polynomial is a coordinate

Let $R=\mathbb C[x]$ and $A=R[y,z,u]$. A polynomial $f\in A$ is an **$R$-coordinate** if it can be completed to a polynomial coordinate system over $R$: there exist $g,h\in A$ with $R[f,g,h]=A$.

**Theorem (Lewis, Theorem 5).** The polynomial

$$
b_2=y+x^2\bigl(xz+y(yu+z^2)\bigr)
$$

is an $R$-coordinate of $A$. Equivalently, there is an $R$-algebra automorphism $\Phi:A\to A$ with $\Phi(y)=b_2$. It fixes $x$ and every complex scalar, and the other two coordinates belong to $A$ itself: no new indeterminate or inversion of $x$ is needed in the conclusion.

Lewis credits Vénéreau and Berson independently with the original construction. For the family $b_m=y+x^m(xz+y(yu+z^2))$, the introduction attributes the coordinate result for $m\ge3$ to Vénéreau; Theorem 5 treats $m=2$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) gives the coefficient ring, here with complex coefficients and indeterminate $x$. An automorphism over that ring cannot use $x$ as one of the three coordinates being changed.
- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md) describes a polynomial map by its tuple of components, and [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md) gives substitution in those components. Here an invertible tuple $(b_2,g,h)$ and its inverse both have coefficients in $R$.

## Proof depends on

- In (6)–(9), the triangular derivation $D=y\,\partial/\partial z-2z\,\partial/\partial u$ is locally nilpotent and fixes $p=yu+z^2$, so over $\mathbb C[x,1/x]$ Lewis forms the automorphism $\psi=\exp((p/x)D)$; [Induced map on localizations away from an element](../../../../RingTheory/ideals-and-constructions/localization-of-rings-and-modules/localization-away-from-an-element-and-prime-avoi/exists-ring-hom-away-comp-eq.md) describes the extension of substitutions fixing $x$ to that localization.
- Formula (11) conjugates a composition of two elementary shears by $\psi$; at $m=2$ its first component is $b_2$ and its [Jacobian determinant of a polynomial endomorphism](../jacobian-det.md), taken in $y,z,u$, is $1$.
- The polynomiality check in the proof of Theorem 5 (also covered by Theorem 13) puts the components back in $R[y,z,u]$, and the overring principle recalled as Theorem 3 then uses invertibility after localization and the unit Jacobian to give invertibility over $R$.
- [The localized Vénéreau change of variables](localized-venereau-change.md)
- [The determinant-one localized conjugate for the second Vénéreau polynomial](second-venereau-localized-conjugate.md)
- [Polynomiality of the second Vénéreau conjugate](second-venereau-conjugate-polynomiality.md)

## Expansion

Justify the instance of Lewis’s overring principle (Theorem 3) used here: a polynomial self-map over $\mathbb C[x]$ with Jacobian determinant $1$ and a polynomial inverse over $\mathbb C[x,x^{-1}]$ has a polynomial inverse over $\mathbb C[x]$. Apply it to the conjugate above to complete $b_2$ to coordinates over $\mathbb C[x]$.

## Related results

- [Vénéreau's Question 1 (reduction of special automorphisms modulo t^m)](../special-automorphism-reduction-surjectiv.md) asks whether a prescribed determinant-one automorphism lifts from a truncated coefficient ring; it does not ask whether $b_2$ is a coordinate.
- [Vénéreau's question on x-preserving automorphisms modulo t squared](../nonliftable-xpreserving-reduction-exists.md) asks about matching an automorphism modulo $t^2$ while fixing a variable, rather than completing a specified polynomial over $\mathbb C[x]$.

## Sources

- Drew Lewis, *Vénéreau-type polynomials as potential counterexamples*, *Journal of Pure and Applied Algebra* **217** (2013), no. 5, 946–957. DOI: `10.1016/j.jpaa.2012.09.018`; Zbl 1304.13013. Locators for [arXiv:1007.2230v3](https://arxiv.org/pdf/1007.2230v3): p. 1 for the coordinate definition, the historical attribution and (1); p. 2 for Theorem 3; pp. 3–4 for (6)–(11) and Theorem 5; pp. 8–9 for the general polynomiality argument in Theorem 13 and its specialization in Corollary 14.
