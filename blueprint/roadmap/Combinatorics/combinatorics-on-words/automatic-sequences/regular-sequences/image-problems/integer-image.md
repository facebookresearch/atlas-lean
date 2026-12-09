# Equality of the image with the integers is undecidable

Fix an integer $k\ge 2$. Theorem J allows a set of term values $S\supseteq\mathbb Z$. Even when the input is a linear representation of an integer-valued $k$-regular sequence $f$, given by a row vector, a column vector and $k$ digit matrices, all over $\mathbb Z$, it is undecidable whether

$$
\{f(n):n\in\mathbb N_0\}=\mathbb Z.
$$

For a polynomial $p\in\mathbb Z[X_1,\ldots,X_t]$, let $h(m)$ be its value on the counts of digits $1,\ldots,t$ in $(m)_K$, where $K=k^r>t$ with $r\ge 1$. Form the three-way perfect shuffle

$$
f(3m)=m+1,\qquad f(3m+1)=-m-1,\qquad f(3m+2)=h(m).
$$

This $k$-regular sequence has an integer linear representation. The first two residue classes give every nonzero integer and never give zero. The third, which uses the polynomial itself rather than its square, gives zero exactly when $p$ has a nonnegative integer solution.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by a Turing machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding a Diophantine solution as a zero term](diophantine-zero-encoding.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §4.2, Theorem J and its proof; §1.3 and §1.5(d).
