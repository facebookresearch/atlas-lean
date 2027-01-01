# Specialization of semi-abelian homomorphisms

Let $R$ be a discrete valuation ring with residue field $k$. Let $G,H$ be smooth separated commutative group schemes of finite type over $R$ whose geometric fibres are extensions of abelian varieties by tori. Restriction to the special fibre is injective:

$$
\operatorname{Hom}_R(G,H)\longrightarrow\operatorname{Hom}_k(G_k,H_k).
$$

Here the maps are homomorphisms of group schemes. No constancy of the toric rank across the two fibres is assumed.

## Depends on

- [Semi-abelian schemes and their Lie algebras](abelian-schemes/homomorphisms-and-lie-algebras-of-semi-abelian-schemes.md)
- [Group schemes over a base](flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md).

## Proof depends on

- [Krull’s intersection theorem over a Noetherian local ring](../../RingTheory/local-rings/adic-and-derived-completion/krull-intersection-theorem.md).
- For a square-zero thickening, differences of two lifts of a morphism into a smooth scheme are derivations with values in the ideal of the thickening. At the identity the differential of the group law is addition.
- A split torus has Laurent polynomial coordinate ring. A homomorphism trivial on the torus in a semi-abelian variety factors through the abelian quotient. Regular functions on an abelian variety are constant.
- A smooth scheme over a discrete valuation ring is flat. A smooth geometrically connected group over a field is geometrically integral. The equalizer of two maps to a separated scheme is closed.
- [Scheme-theoretic density of the generic fibre for a flat scheme](../schemes-and-morphisms/flat-morphisms-and-descent/scheme-theoretic-dominance/is-scheme-theoretically-dominant-pullbac.md).

## Expansion

Check the fibrewise definition of semi-abelian schemes. Compare a homomorphism with zero modulo successive powers of a uniformizer. Each difference is a homomorphism from the special fibre to a vector group. Over an algebraic closure, compare Laurent coefficients to exclude such maps from a torus, then use the abelian quotient. Apply Krull intersection at the closed point of the identity section, not to the ring of functions on an arbitrary open set.

## Sources

- The argument uses the semi-abelian fibre description and Krull intersection linked above.
