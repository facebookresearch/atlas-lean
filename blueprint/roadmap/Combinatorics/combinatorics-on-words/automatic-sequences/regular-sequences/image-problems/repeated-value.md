# Occurrence of a repeated value is undecidable

Fix an integer $k\ge 2$. Theorem L allows a set of term values $S\supseteq\mathbb N_0$. Even when the input is a linear representation of a $k$-regular sequence $f$ with nonnegative terms, given by a row vector, a column vector and $k$ digit matrices, all over $\mathbb Z$, it is undecidable whether there exist $i,j\in\mathbb N_0$ with $i<j$ and $f(i)=f(j)$. The two indices need not be consecutive.

For $p\in\mathbb Z[X_1,\ldots,X_t]$, let $h(m)$ be its value on the counts of digits $1,\ldots,t$ in $(m)_K$, where $K=k^r>t$ with $r\ge 1$. The reduction takes the partial sums

$$
f(n)=\sum_{0\le m<n}h(m)^2,\qquad f(0)=0.
$$

This gives a nonnegative $k$-regular sequence with an integer linear representation. If $p$ has no nonnegative integer zero then every increment is positive, so no value repeats. If $h(m)=0$ then $f(m)=f(m+1)$, giving a repeated value even when $m=0$.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by a Turing machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding a Diophantine solution as a zero term](diophantine-zero-encoding.md)
- [Effective termwise multiplication of $k$-regular sequences](termwise-product.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §4.2, Theorem L and its proof (partial sums), and §1.3.
