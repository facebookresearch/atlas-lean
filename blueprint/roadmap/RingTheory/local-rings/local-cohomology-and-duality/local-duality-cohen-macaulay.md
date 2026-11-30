# Local duality for a Cohen–Macaulay local ring

Let $(A, \mathfrak m, \kappa)$ be a [Cohen–Macaulay local ring](../depth-and-regular-sequences/cohen-macaulay-local-ring.md)
of dimension $d$ with a normalized [dualizing complex](dualizing-complex.md), for instance a complete
one, and let $\omega_A$ be its dualizing module and $E$ an [injective hull](injective-hull.md) of
$\kappa$. Then the dualizing complex is $\omega_A[d]$, the module $\omega_A$ is maximal
Cohen–Macaulay, and for every finitely generated $A$-module $M$ and every $i$

$$
\operatorname{Ext}^{d-i}_A(M, \omega_A)^\wedge \cong \operatorname{Hom}_A\big(H^i_{\mathfrak m}(M), E\big),
$$

where ${}^\wedge$ is $\mathfrak m$-adic completion.

## Proof sketch

For a Noetherian local ring with normalized dualizing complex, $A$ is Cohen–Macaulay exactly when
$\omega_A^\bullet$ has cohomology in a single degree, and then $\omega_A^\bullet = \omega_A[d]$.
Substituting this into the [local duality theorem](matlis-and-local-duality.md) gives
$\operatorname{Ext}^{-i}_A(M, \omega_A[d]) = \operatorname{Ext}^{d-i}_A(M, \omega_A)$.

## Expansion

A good expansion of this node links, under Proof depends on, the results its proof uses that have no page of their own: for a Noetherian local ring with normalized dualizing complex, Cohen–Macaulay is equivalent to the dualizing complex having cohomology in a single degree (Stacks Lemma 47.20.2).

## Depends on

- [Cohen–Macaulay local ring](../depth-and-regular-sequences/cohen-macaulay-local-ring.md)
- [Dualizing complex of a Noetherian ring](dualizing-complex.md)
- [Local cohomology of a module](local-cohomology.md)
- [Injective hull of a module](injective-hull.md)

## Proof depends on

- [Local duality theorem](matlis-and-local-duality.md)

## Sources

- The Stacks Project, Section 47.20 (Cohen-Macaulay rings), Lemma 47.20.2, <https://stacks.math.columbia.edu/tag/0DW4>.
- The Stacks Project, Section 47.18 (The local duality theorem), Lemma 47.18.4, <https://stacks.math.columbia.edu/tag/0A81>.
- The Stacks Project, Section 51.4 (Cohomological dimension), proof of Lemma 51.4.9, <https://stacks.math.columbia.edu/tag/0DX6>.
