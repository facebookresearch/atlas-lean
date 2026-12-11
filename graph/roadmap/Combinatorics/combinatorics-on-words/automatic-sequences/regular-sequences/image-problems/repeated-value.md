# Occurrence of a repeated value is undecidable

Fix an integer $k\ge 2$ and a set of allowed term values $S\supseteq\mathbb N_0$. Given a finitely represented $k$-regular sequence $f$ over $S$, it is undecidable whether there exist $i,j\in\mathbb N_0$ with $i<j$ and $f(i)=f(j)$. The two indices need not be consecutive.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by a Turing machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding a Diophantine solution as a zero term](diophantine-zero-encoding.md)
- [Effective sums and products of regular sequences](../pointwise-operations.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Remarks

Krenn and Shallit's proof (§4.2, Theorem L), paraphrased: let $h(m)$ be the value of an integer polynomial $p$ on the counts of digits $1,\ldots,t$ in the expansion of $m$ in a power of base $k$. Take the partial sums

$$
f(n)=\sum_{0\le m<n}h(m)^2.
$$

The claim is that a value repeats exactly when $p$ has a zero in $\mathbb N_0^t$. Without a solution every increment is positive, so the partial sums increase strictly. A solution gives an index $m$ with zero increment and hence $f(m)=f(m+1)$.

## Expansion

Digit and index conventions (derived, not stated in the source): choose $K=k^r>t$ with $r\ge 1$ so that the digit $t$ exists. The partial-sum sequence has nonnegative terms and an integer linear representation. At $m=0$ the same argument applies: the empty sum gives $f(0)=0$, and if $h(0)=0$ then $f(1)=f(0)$.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v2](https://arxiv.org/abs/2005.09507v2), §4.2, Theorem L and its claim (partial sums), and §1.3.
