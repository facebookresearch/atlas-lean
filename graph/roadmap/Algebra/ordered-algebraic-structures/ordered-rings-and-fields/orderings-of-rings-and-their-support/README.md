# Orderings of rings and their support

The support of a subsemiring consists of the elements for which it contains both signs. Two different hypotheses make that support absorb multiplication: sign coverage of the whole ring, or invertibility of two for a proper preordering. An ordering requires both sign coverage and prime support. Over a field a proper preordering already has zero support, even without sign coverage.

## Two cone conditions

- [Proper preordering of a commutative ring](proper-preordering.md)
- [Ordering of a commutative ring by a prime cone](ring-ordering.md)
- [Every ring ordering is a proper preordering](from-ordering-to-preordering.md)

## Support and a product test

- [The support ideal of a sign-spanning subsemiring](ideal-of-a-sign-spanning-subsemiring.md)
- [Recognizing a ring ordering by a negative-product test](negative-product-test.md)
- [The support is closed under multiplication by ring elements when two is a unit](support-and-invertibility-of-two.md)

## The field case

- [A proper preordering of a field has zero support](pointed-over-a-field.md)

## Related results

- [Maximal proper preorderings of a field](https://github.com/facebookresearch/atlas-lean/blob/5c6b2a42fdac92ef2c880ff8a92d8f00a78a20e2/graph/roadmap/Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/maximal-preorderings.md)
- [Level of a field or ring](https://github.com/facebookresearch/atlas-lean/blob/9d0e435cba16cd92eb4ad2edb0335357c3f86d3b/graph/roadmap/Algebra/rings-and-fields/levels-and-pythagoras-numbers/level.md)
- [Pythagoras number of a field or ring](https://github.com/facebookresearch/atlas-lean/blob/9d0e435cba16cd92eb4ad2edb0335357c3f86d3b/graph/roadmap/Algebra/rings-and-fields/levels-and-pythagoras-numbers/pythagoras-number.md)

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1 (May 2022), Definition 1.2.1 and Proposition 1.2.4, pp. 7–8; Definition 3.1.7 and Propositions 3.1.8–3.1.9, pp. 60–61; Proposition 3.2.1, p. 64. The ring results in the notes concern commutative rings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the cone conditions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Ordering/Defs.lean#L37-L105), [the support as a left ideal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Subsemiring/Support.lean#L28-L54), and [the product, absorption and pointedness tests](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Ordering/Basic.lean#L34-L89).
