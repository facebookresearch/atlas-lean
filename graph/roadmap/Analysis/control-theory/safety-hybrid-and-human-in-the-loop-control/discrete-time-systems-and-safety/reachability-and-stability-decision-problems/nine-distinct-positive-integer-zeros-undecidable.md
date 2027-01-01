# Undecidability of zeros in nine distinct positive integers

With the number of unknowns fixed at nine, no algorithm halts on every input polynomial $P \in \mathbb{Z}[x_1,\ldots,x_9]$ and answers yes exactly when

$$
\exists n_1,\ldots,n_9 \in \{1,2,3,\ldots\},\qquad
P(n_1,\ldots,n_9)=0 \quad\text{and}\quad n_i \ne n_j \text{ for all } 1\le i<j\le 9 .
$$

The degree is unrestricted. Unlike the [variable-arity problem](distinct-positive-integer-zeros-undecidable.md), the input specifies only the polynomial. Unlike [Jones's nine-unknown problem](../../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md), the coordinates must be nonzero and pairwise distinct.

## Depends on

- [Hilbert's tenth problem with pairwise distinct positive integers](distinct-positive-integer-zeros.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Hilbert's tenth problem over the natural numbers is undecidable with nine unknowns](../../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md)
- [Positive integer zeros and partitions of the variables](positive-zeros-and-variable-partitions.md)

## Expansion

A partition of the nine variables may have fewer than nine blocks, and the polynomial it gives then has fewer than nine unknowns. The reduction pads such a polynomial with unused variables. Fresh positive integers for the new coordinates keep all nine values pairwise distinct.

## Sources

- T. Karimov, E. Kelmendi, J. Ouaknine and J. Worrell, [*Multiple reachability in linear dynamical systems*][karimov2025multiple], LICS 2025, IEEE, pp. 651–663, arXiv:2403.06515v2, Problem III.1 and Proposition III.3 (not read; unverified).

[karimov2025multiple]: https://arxiv.org/abs/2403.06515v2
