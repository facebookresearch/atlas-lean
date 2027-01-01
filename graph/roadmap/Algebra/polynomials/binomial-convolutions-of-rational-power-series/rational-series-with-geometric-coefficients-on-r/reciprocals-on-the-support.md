# Rationality after reciprocating the nonzero coefficients

Let $K$ be a field and let $S(x)=\sum_{n\ge0}s_n x^n$ be rational over $K$. Form the series

$$S^\sharp(x)=\sum_{\substack{n\ge0\\s_n\ne0}}s_n^{-1}x^n.$$

Then $S^\sharp$ is rational over $K$ if and only if the nonzero coefficients of $S$ belong to a single finitely generated subgroup of $K^\times$.

The coefficient of $x^n$ in $S^\sharp$ is zero when $s_n=0$. This is inversion on the support for coefficientwise multiplication, not the reciprocal $1/S(x)$ for ordinary multiplication of series. In particular the construction does not require $s_0\ne0$.

## Depends on

- [The Pólya condition on the coefficients of a rational series](multiplicative-coefficient-group.md)
- [Semirings and formal power series on a free monoid](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/semirings-and-formal-power-series.md), for the support of the series.
- [Field](../../../rings-and-fields/field.md)

## Proof depends on

- [The residue-class form of a rational Pólya series](geometric-residue-classes.md), for the univariate implication from the Pólya condition to rational reciprocals on each nonzero class.
- [A common coefficient ring for finitely many rational series](common-coefficient-ring-for-rational-series.md)
- [Units of a finitely generated subring of a field](units-of-a-finitely-generated-subring-of-a-field.md)
- [Formal geometric series](../../../../RingTheory/formal-power-series/majorants-convergence-and-coefficient-bounds/formal-geometric-series.md)

## Expansion

Check the source for the one-letter specialization and its convention at zero coefficients. For the converse put both series in the same coefficient ring before taking its unit group. For the forward implication correct the finitely many exceptional coefficients after inverting the geometric tails.

## Related results

- [Hadamard products of rational series](../hadamard-product-rational.md), for the coefficientwise product, not an inverse for the Cauchy product.

## Sources

- J. Bell and D. Smertnig, *Noncommutative rational Pólya series*, Selecta Mathematica 27 (2021), article 34, arXiv:1906.07271v3.
