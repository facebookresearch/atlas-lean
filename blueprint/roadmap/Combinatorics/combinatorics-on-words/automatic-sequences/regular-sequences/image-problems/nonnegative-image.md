# Equality of the image with the nonnegative integers is undecidable

Fix an integer $k\ge 2$. Theorem I allows a set of term values $S\supseteq\mathbb N_0$. Even when the input is a linear representation of a $k$-regular sequence $f$ with nonnegative terms, given by a row vector, a column vector and $k$ digit matrices, all over $\mathbb Z$, it is undecidable whether

$$
\{f(n):n\in\mathbb N_0\}=\mathbb N_0.
$$

For $p\in\mathbb Z[X_1,\ldots,X_t]$, choose $K=k^r>t$ with $r\ge 1$. Let $h(m)$ be $p$ evaluated on the counts of digits $1,\ldots,t$ in $(m)_K$. Interleave the two sequences by setting $f(2m)=m+1$ and $f(2m+1)=h(m)^2$. This effective perfect shuffle has only nonnegative values. Its even positions give every positive integer, so the image equals $\mathbb N_0$ exactly when the odd positions supply zero, that is, when $p$ has a zero in $\mathbb N_0^t$.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by a Turing machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding a Diophantine solution as a zero term](diophantine-zero-encoding.md)
- [Effective termwise multiplication of $k$-regular sequences](termwise-product.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §4.2, Theorem I and its proof; §1.3 and §1.5(d).
