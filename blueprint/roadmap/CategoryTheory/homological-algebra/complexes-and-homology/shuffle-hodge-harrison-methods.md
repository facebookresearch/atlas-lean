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

The [polynomial cyclic Hodge filtration](../../../Algebra/not-yet-classified/dgcyclic-hodge-models/README.md)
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

- [Derived categories of abelian categories](../homotopy-and-derived-categories/derived-category.md) for the derived comparisons
- [The coefficient Hochschild bar](the-canonical-coefficient-hochschild-bar/README.md)
- [Mixed complexes and cyclic totalizations](mixed-complexes/cyclic-totalization-methods.md)
- [Cotangent complexes and deformation obstructions](../../../RingTheory/algebras-and-differentials/cotangent-and-deformation-methods.md)

## Proof depends on

- [Tensor product of complexes](tensor-product-chain-complexes.md)
- [Polynomial cyclic Hodge models](../../../Algebra/not-yet-classified/dgcyclic-hodge-models/README.md)
- [Exterior presentations of the de Rham differential](../../../RingTheory/algebras-and-differentials/exterior-presentations-of-the-de-rham-differenti/README.md)

## Sources

- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998,
  [book](https://doi.org/10.1007/978-3-662-11389-9).
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  [book](https://doi.org/10.1017/CBO9781139644136), Chapter 9.
