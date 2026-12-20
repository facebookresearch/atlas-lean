# Finite unramified morphisms as disjoint unions of closed immersions étale-locally

Let $f:Y\to X$ be a finite unramified morphism of schemes and $x\in X$. Here unramified
means locally of finite type and formally unramified. There are an étale map $U\to X$, a
point $u\in U$ over $x$ and a decomposition into open and closed subschemes

$$
Y\times_X U=\coprod_{i=1}^n V_i
$$

such that every $V_i\to U$ is a closed immersion whose image contains $u$. The residue
field of $u$ need not equal that of $x$. The integer $n$ is finite and may be zero:
for an empty fibre at $x$ the whole pullback is empty on such a neighbourhood.

## Depends on

- [Finiteness and local finite type](../../../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/finiteness-from-integrality-and-local-finite-typ/statement.md)
- [The affine test for formal unramifiedness](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/formally-unramified-morphisms/the-affine-test-for-formal-unramifiedness.md)
- [Étale morphisms of schemes](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md)
- [The immersion condition](../../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/immersions-of-schemes/the-immersion-condition.md), with closed image here

## Proof depends on

- [The algebra of a finite étale scheme over a separably closed field](../../../../group-schemes/constant-group-schemes/finite-etale-sections-equiv-pi.md)
- [The primitive element theorem](../../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/primitive-element-theorem.md)
- [Separating the points of a finite fibre by idempotents](separating-a-finite-fibre-by-idempotents.md)
- [Decomposition by a complete family of central idempotents](../../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/central-idempotents-split-a-semiring.md)
- [Local Nakayama](../../../../../RingTheory/modules/nakayama-and-finite-modules/local-nakayama.md)

## Expansion

Two separate local questions remain: realizing a finite separable splitting field of the
fibre by a pointed étale neighbourhood, and recognizing a closed immersion near a fibre
whose algebra is the residue field. The latter requires a statement for finite algebras
without assuming flatness. The idempotent for the part missing the fibre must also be
accounted for.

## Sources

- The result is derived here. The linked pages supply the conventions for scheme maps.
  For the criterion for étaleness, see the mathlib Community, *mathlib4*, revision
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified`
  in `Mathlib/AlgebraicGeometry/Morphisms/Etale.lean`, lines 134–137.
- Locator inherited from the splitting theorem:
  The Stacks Project, <https://stacks.math.columbia.edu>, revision
  `a04446e57ec1fbc252a871afcec7752fb2807b14`, Lemma 41.17.3 (Tag 04HJ) (not read; unverified).
