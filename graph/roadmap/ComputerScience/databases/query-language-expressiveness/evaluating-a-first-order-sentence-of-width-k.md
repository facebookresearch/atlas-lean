# Evaluating a first-order sentence of width k

The width of a first-order formula is the largest number of free variables of any of its subformulas.

**Theorem (Libkin, Proposition 6.6).** Let $\sigma$ be a finite relational vocabulary, $\Phi$ a first-order
sentence over $\sigma$ of width $k$, and $\mathcal A$ a finite $\sigma$-structure. Whether
$\mathcal A \models \Phi$ can be decided in time

$$
O\bigl(\lVert \Phi \rVert \cdot \lVert \mathcal A \rVert^{k}\bigr),
$$

where $\lVert \mathcal A \rVert$ and $\lVert \Phi \rVert$ are the encoding lengths of the structure and of the
sentence defined in [data, expression and combined complexity](data-expression-and-combined-complexity.md).

## Remarks

The source's claims beyond the statement above. The source notes that, for a fixed sentence, this bound
gives a polynomial-time evaluation algorithm, and that its exponent $k$ makes it expensive on large
structures (Libkin, Section 6.6, pp. 99–100). It also derives the polynomial-space upper bound for the
combined complexity of first-order logic from the same evaluation method (proof of Theorem 6.16, p. 99); see
[first-order query evaluation is PSPACE-complete in combined complexity](first-order-query-evaluation-is-pspace-complete.md).

## Expansion

This node states a precise result. A good expansion adds a page for each pending prerequisite below and
links it under the dependency sections.

- Statement prerequisite: Algorithm cost model.

## Depends on

- [Data, expression and combined complexity](data-expression-and-combined-complexity.md)
- [Logics on finite structures as query languages](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/logics-on-finite-structures-as-query-languages.md)

## Proof depends on

None.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (author's copy), Section 6.2, the definition of width and Proposition 6.6 with its proof (pp. 92–93). <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>
