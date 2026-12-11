# Equality of the image with the nonnegative integers is undecidable

Fix an integer $k\ge 2$ and a set of allowed term values $S\supseteq\mathbb N_0$. Given a finitely represented $k$-regular sequence $f$ over $S$, it is undecidable whether

$$
\{f(n):n\in\mathbb N_0\}=\mathbb N_0.
$$

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by a Turing machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding a Diophantine solution as a zero term](diophantine-zero-encoding.md)
- [Effective sums and products of regular sequences](../pointwise-operations.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Remarks

Krenn and Shallit's proof (§4.2, Theorem I), paraphrased: given an integer polynomial $p$ in $t$ variables, let $h(m)$ be its value on the counts of digits $1,\ldots,t$ in the expansion of $m$ in a power of base $k$. Set $f(2m)=m+1$ and $f(2m+1)=h(m)^2$. The even positions supply every positive integer. The claim in the proof is that the image is all of $\mathbb N_0$ exactly when $p$ has a zero in $\mathbb N_0^t$: zero can occur only at an odd position, and every solution gives such a position.

## Expansion

Choice of digits (derived, not stated in the source): take $K=k^r>t$ with $r\ge 1$, so that $t$ itself is an available digit. This effective perfect shuffle has only nonnegative values and can be given by integer matrices and vectors; no additional term values from $S$ are needed.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v2](https://arxiv.org/abs/2005.09507v2), §4.2, Theorem I and its claim; §1.3 and §1.5(d).
