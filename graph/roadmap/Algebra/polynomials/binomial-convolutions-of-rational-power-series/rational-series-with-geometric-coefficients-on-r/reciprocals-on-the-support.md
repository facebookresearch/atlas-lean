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
- [Finitely generated algebra](../../../../RingTheory/algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md), for the common coefficient algebra in the converse.
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Expansion

Specialize Bell–Smertnig, Theorem 1.2(a) and (e) (p. 3), to one letter over a field. For the reverse implication, formalize the unit-group finiteness input for the coefficient ring used in §8, Lemma 8.2 (p. 29).

## Related results

- [Hadamard products of rational series](../hadamard-product-rational.md), for the coefficientwise product, not an inverse for the Cauchy product.

## Sources

- One-letter field case of J. Bell and D. Smertnig, [*Noncommutative rational Pólya series*](https://arxiv.org/pdf/1906.07271v3), arXiv:1906.07271v3 (29 January 2021), §1, Theorem 1.2(a) and (e), p. 3. See also §8, Lemmas 8.1–8.2, p. 29. Published in *Selecta Mathematica* 27 (2021), article 34.
