# Hilbert's tenth problem over the positive integers

An input is a positive integer $k$ and a polynomial $P \in \mathbb{Z}[x_1,\ldots,x_k]$. The question is whether

$$
\exists (n_1,\ldots,n_k) \in \{1,2,3,\ldots\}^k,\qquad P(n_1,\ldots,n_k)=0 .
$$

The coordinates may repeat. Only the unknowns are required to be positive: the coefficients may be negative or zero. There is no bound on the degree.

Use the finite input convention below with integer coefficients: each term has a list of $k$ nonnegative exponents and a code for an integer coefficient. For definiteness, $2a$ codes $a$ and $2a+1$ codes $-a-1$ for $a \ge 0$ an integer. The polynomial is the sum of the terms, with the empty list representing zero.

## Depends on

- [Inputs of Hilbert's tenth problem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/h10-input.md)
- [Instances of Hilbert's tenth problem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-instance.md)
- [The polynomial of an input](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/poly.md)

## Proof depends on

None.

## Sources

- T. Karimov, E. Kelmendi, J. Ouaknine and J. Worrell, [*Multiple reachability in linear dynamical systems*][karimov2025multiple], LICS 2025, IEEE, pp. 651–663, arXiv:2403.06515v2, Section III, Proposition III.2, the starting problem (not read; unverified).
- For the input convention: `Cslib.Decidability.HilbertTenth.H10Input`, `H10Input.IsInstance` and `H10Input.poly` in `library/CSLibExt/Computability/Decidability/HilbertTenthOverRing.lean`. The choice of integer codes is local to this formulation.

[karimov2025multiple]: https://arxiv.org/abs/2403.06515v2
