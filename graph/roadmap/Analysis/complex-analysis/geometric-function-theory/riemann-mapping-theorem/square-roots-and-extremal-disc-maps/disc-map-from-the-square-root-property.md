# The global square-root property yields a Riemann map on a proper plane domain

Let $U\subsetneq\mathbb C$ be a plane domain on which every nowhere-zero holomorphic function has a holomorphic square root. Then $U$ is biholomorphic to $\mathbb D$. The proper-domain condition is essential to the disc conclusion: the proof starts with an omitted point of the plane.

## Depends on

- [The global holomorphic square-root property of a plane domain](global-square-root-property.md)
- [Open unit disc](../unit-disk.md)
- [Biholomorphic maps between open sets of the plane](../is-biholomorphic-on.md)

## Proof depends on

- [Open mapping theorem for Riemann surfaces](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-open-mapping-one-dim.md): for $q\notin U$, a root $g$ of $z-q$ is injective with open image disjoint from its negative; this leaves an open disc missing from $g(U)$.
- [Automorphisms of the open unit disc](../../unit-disc-automorphisms.md): invert about the omitted disc and recenter to obtain a holomorphic injection into the unit disc taking the chosen base point to zero.
- [Montel's theorem](../../../cauchy-theory/normal-families/montel.md): extract a locally uniform subsequence from a sequence of normalized injections whose derivative magnitudes approach the supremum.
- [Weierstrass convergence theorem for derivatives](../../../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/tendsto-locally-uniformly-on-fderiv.md): the derivatives converge at the base point, where the supremum is positive.
- [An omitted disc value gives a strict improvement of the base-point derivative](derivative-improvement-at-an-omitted-value.md): if an extremal injection missed a value, this would increase its base-point derivative.
- [An injective holomorphic map is biholomorphic onto its image](../../injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md): surjectivity onto the disc now gives a biholomorphism.

## Expansion

Attach the injective-or-constant conclusion of Corollary 5.4.9 for the locally uniform limit of the extremizing injections, as used on p. 158 in the proof of Theorem 6.3.1.

## Related topics

- [Riemann mapping theorem](../riemann-mapping-normalized.md): the existing result assumes simple connectedness and also imposes a derivative normalization.
- [Existence of an extremal injective map into the unit disc](../exists-mem-admissible-family-norm-deriv.md): the base extremum result for a subdomain of the disc gives attainment, not this surjectivity conclusion from global square roots.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §6.3, Remark 6.3.4, p. 158, reading the proof of Theorem 6.3.1, pp. 156–158, with the stated square-root hypothesis.
