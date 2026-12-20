# Shuffle operations, Hodge pieces, and Harrison comparison

For a commutative algebra A over a commutative ring R, signed shuffle operations
organize the Hochschild chains and their coefficient maps. Over a rational
ground ring, Eulerian idempotents split those chains into weight pieces. Harrison
and André–Quillen comparison concerns a particular piece together with a precise
degree shift and cotangent model.

The chain operations, rational splitting, and cotangent comparison are distinct
construction stages. Integral shuffle identities can be meaningful even when
the denominators required by an Eulerian decomposition are unavailable.

## Expansion

### Mathematical dependency scaffold

1. Define signed shuffles on the actual normalized tensor chains. Prove their
   boundary identities and coefficient naturality through the tensor symmetry
   and its Koszul signs.
2. Construct the shuffle relations and Harrison quotient. Specify the symmetric
   bimodule coefficients and the algebra commutativity used by each identity.
3. Under rational hypotheses, prove the Eulerian operators are orthogonal
   idempotents summing to the identity and identify their chain subcomplexes.
4. Determine how the Connes operator acts on weights. Build the corresponding
   cyclic Hodge pieces and compare their filtration maps with the mixed complex.
5. Compare the appropriate Harrison piece with a polynomial cotangent model.
   State the coefficients, ordinary or derived interpretation, and degree shift
   before separating this comparison into individual results.

### Operations and rational decomposition

A chain-level shuffle law must record the parity of each permutation and the
degrees of the elements moved. Multiplication, tensor interchange, and the
Hochschild boundary should share these conventions. Naturality includes
nonidentity algebra maps and maps of symmetric coefficient bimodules.

For a commutative Q-algebra, the rational Eulerian decomposition should provide
actual projections and inclusions, not just an abstract direct-sum isomorphism
of homology groups. Identify which operators preserve a weight and which change
it. The weight behavior of B must follow from its explicit chain formula.

The [polynomial cyclic Hodge filtration](../../../../Algebra/not-yet-classified/dgcyclic-hodge-models/README.md)
is a concrete point of comparison. Its polynomial steps and coefficient maps
should be related to the general weight construction through explicit maps,
with each comparison retaining its own algebraic hypotheses.

### Harrison and cotangent comparison

For n ≥ 1, the rational comparison to investigate has the homological indexing

$$
\operatorname{Harr}^{\mathrm{der}}_n(A/R;M)
\cong D_{n-1}(A/R;M),
$$

where the right side is André–Quillen homology computed by the cotangent complex
with coefficients M. Construct the comparison from shuffle and cotangent maps
on a polynomial resolution. Prove its model independence and coefficient
naturality, including the shift by one.

The classical coefficient-aware comparison over a characteristic-zero field is the
natural Harrison–cotriple comparison of Barr. The relative derived target over an arbitrary
rational ground ring is retained: construct its map on polynomial or cofibrant models and
on their universal differential modules before tensoring coefficients. Operadic bar/Koszul
comparison supplies a model method, but a comparison of symmetric-group complexes must
still be passed to the actual algebra models. Required projectivity belongs to those
chosen free resolution terms; it is not an extra assumption that the algebra or coefficient
module itself is projective.

An ordinary Harrison complex computes this derived construction only under the
conditions supplied by its computation theorem. Rationality belongs to the
Harrison comparison and Eulerian splitting; it is not a premise for defining the
cotangent complex of a general commutative ring map.

For smooth algebras, compare the weight pieces with exterior differential forms
through the actual Hochschild-to-forms map. The derived version requires derived
exterior powers of the cotangent complex and their comparison. State the
smoothness, flatness, and rational conditions of each form of the result.

### Exit criteria

- Signed shuffle operations and their relations are defined on specified chain
  objects and commute with boundaries and coefficient maps.
- Rational Eulerian projections split the chain complex with explicit
  orthogonality, sum, and weight formulas.
- The cyclic weight construction identifies the action of B and its relation
  to the Hodge filtration and SBI maps.
- Harrison comparison gives a specified chain map, the correct homological
  shift, and separate ordinary-computation hypotheses.
- Smooth and derived exterior-form comparisons have precise scopes; examples
  retain a nonzero weight class and a sign-sensitive tensor calculation.

## Depends on

- [The derived category](../../homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [The coefficient Hochschild chain complex](the-canonical-coefficient-hochschild-bar/chain-complex.md)
- [Mixed and cyclic totalization methods](mixed-complexes/cyclic-totalization-methods.md)
- [Cotangent homology with coefficients](../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/cotangent-coefficients.md)
- [Cotangent maps for commutative squares](../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/cotangent-functoriality.md)

## Proof depends on

- [Tensor product of complexes](../bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)
- [Polynomial cyclic Hodge filtration](../../../../Algebra/not-yet-classified/dgcyclic-hodge-models/hodge-filtration-model.md)
- [The exterior presentation of differential forms](../../../../RingTheory/algebras-and-differentials/de-rham-complexes-and-connections/exterior-presentations-of-the-de-rham-differenti/exterior-presentation.md)

## Sources

- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998, [Smooth Algebras and Other Examples](https://doi.org/10.1007/978-3-662-11389-9_3), [Operations on Hochschild and Cyclic Homology](https://doi.org/10.1007/978-3-662-11389-9_4).
- Daniel Quillen, [*On the (co-)homology of commutative rings*](https://doi.org/10.1090/pspum/017/0257068), Proceedings of Symposia in Pure Mathematics, 1970.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Hochschild and Cyclic Homology”.
- Michael Barr, [*Harrison homology, Hochschild homology and triples*](https://doi.org/10.1016/0021-8693(68)90062-8), Journal of Algebra, 1968; [author copy](https://www.math.mcgill.ca/barr/papers/harr-hoch.pdf), for the natural characteristic-zero field comparison with symmetric module coefficients.
- Benoit Fresse, [*Koszul duality of operads and homology of partition posets*](https://doi.org/10.1090/conm/346/06287), Contemporary Mathematics, 2004; [open preprint](https://arxiv.org/abs/math/0301365), for operadic model comparisons over a commutative ground ring.
