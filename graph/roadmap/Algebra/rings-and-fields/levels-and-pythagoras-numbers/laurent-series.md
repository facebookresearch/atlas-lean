# The Pythagoras number of a one-variable Laurent series field

Let $k$ be a field of characteristic different from two. For the formal Laurent series field in one variable one has

$$p(k((t)))=\begin{cases}p(k),& k\text{ formally real},\\s(k)+1,& k\text{ nonreal}.\end{cases}$$

Thus the real-field formula uses the Pythagoras number of $k$, while the nonreal-field formula uses its finite level.

## Depends on

- [Field](../field.md)
- [Level of a field or ring](level.md)
- [Pythagoras number of a field or ring](pythagoras-number.md)

## Proof depends on

- [Levels and Pythagoras numbers of a valuation ring](valuation-rings.md)

## Expansion

The outstanding proof input is the equality case of the nondyadic Henselian discrete-valuation bound in Hu’s Proposition 3.1 for the power series valuation with residue field $k$.

## Related results

- [Formal Laurent series](https://github.com/facebookresearch/atlas-lean/blob/d9c733b272052b8552fe1a55b5481666fb003a7c/graph/roadmap/RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/bounded-below-coefficients.md)
- [The fraction field of the power series ring over a field](https://github.com/facebookresearch/atlas-lean/blob/d9c733b272052b8552fe1a55b5481666fb003a7c/graph/roadmap/RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/field-of-fractions.md)
- [When a field admits an order](https://github.com/facebookresearch/atlas-lean/blob/5c6b2a42fdac92ef2c880ff8a92d8f00a78a20e2/graph/roadmap/Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/field-orderability.md)

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), arXiv:1303.1005v2, (2.3), p. 4, definition of the modified invariant, and (3.2), p. 5, for the one-variable Laurent series formula, with Proposition 3.1 immediately preceding it.
