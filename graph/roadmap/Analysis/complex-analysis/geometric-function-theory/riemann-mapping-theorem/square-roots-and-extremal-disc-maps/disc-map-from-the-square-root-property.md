# The global square-root property yields a Riemann map on a proper plane domain

Let $U\subsetneq\mathbb C$ be a plane domain on which every nowhere-zero holomorphic function has a holomorphic square root. Then $U$ is biholomorphic to $\mathbb D$. The proper-domain condition is essential to the disc conclusion: the proof starts with an omitted point of the plane.

## Depends on

- [The global holomorphic square-root property of a plane domain](global-square-root-property.md)
- [Open unit disc](../unit-disk.md)
- [Biholomorphic maps between open sets of the plane](../is-biholomorphic-on.md)

## Proof depends on

- [Open mapping theorem for Riemann surfaces](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-open-mapping-one-dim.md): for $q\notin U$, a root $g$ of $z-q$ is injective with open image disjoint from its negative; this leaves an open disc missing from $g(U)$.
- [Automorphisms of the open unit disc](../../unit-disc-automorphisms.md): after reciprocal scaling about a point in the omitted disc, recenter the resulting injection to obtain $j:U\to\mathbb D$ with $j(p)=0$.
- [An injective holomorphic map is biholomorphic onto its image](../../injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md): $j$ identifies $U$ with the open connected set $\Omega=j(U)\subseteq\mathbb D$ containing zero; at the end the same result gives a holomorphic inverse for the surjective injection.
- [Existence of an extremal injective map into the unit disc](../exists-mem-admissible-family-norm-deriv.md): apply attainment on $\Omega$ at zero. Composition with $j$ is a bijection of the normalized families and multiplies all base-point derivative magnitudes by the same positive factor $|j'(p)|$.
- [An omitted disc value gives a strict improvement of the base-point derivative](derivative-improvement-at-an-omitted-value.md): if an extremal injection missed a value, this would increase its base-point derivative.

## Related topics

- [Riemann mapping theorem](../riemann-mapping-normalized.md): the existing result assumes simple connectedness and also imposes a derivative normalization.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §6.3, Remark 6.3.4, p. 158, reading the proof of Theorem 6.3.1, pp. 156–158, with the stated square-root hypothesis.
