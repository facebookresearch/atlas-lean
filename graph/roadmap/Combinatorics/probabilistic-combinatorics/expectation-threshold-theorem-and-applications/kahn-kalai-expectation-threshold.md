# The Kahn-Kalai expectation threshold q(F)

Let $X$ be finite and let $\mathcal F\subseteq 2^X$ be any family. A cover is a family
$\mathcal G\subseteq 2^X$ such that each $T\in\mathcal F$ contains some $S\in\mathcal G$.
The family $\mathcal F$ is *$p$-small* if it has a cover of cost
$\sum_{S\in\mathcal G}p^{|S|}\le 1/2$. Write $q(\mathcal F)$, also denoted $q_c(\mathcal F)$,
for the supremum **in $[0,1]$** of the parameters $0<p<1$ for which $\mathcal F$ is $p$-small.
The supremum is zero if there is no such parameter.

## Remarks

- [The expectation threshold lower-bounds the half-probability threshold](expectation-threshold-lower-bounds-the-threshold.md)
- [The integral expectation-threshold is at most the fractional one](../thresholds-and-expectation-thresholds/q-c-le-q-f.md)
- [The half-probability threshold](../thresholds-and-expectation-thresholds/p-c.md)
- [The fractional expectation-threshold](../thresholds-and-expectation-thresholds/q-f.md)
- [Weakly $p$-small families](../thresholds-and-expectation-thresholds/is-weakly-small.md)

## Sources

- Jeff Kahn and Gil Kalai, [*Thresholds and expectation thresholds*](https://math.huji.ac.il/~kalai/030406.pdf), authors’ version, p. 1, Conjecture 1(a)–(b) and the paragraph following it (strict budget and supremum); published in *Combinatorics, Probability and Computing* 16(3) (2007).
- Michel Talagrand, "Are many small sets explicitly small?", STOC (2010).
- Jinyoung Park and Huy Tuan Pham, [*A proof of the Kahn–Kalai conjecture*](https://arxiv.org/abs/2203.17207v2), §1, p. 1, immediately after (1)–(2) (maximum with cost at most $1/2$); published in *Journal of the AMS* 37(1) (2024).
- Bryan Park and Jan Vondrák, [*A simple proof of the non-uniform Kahn–Kalai conjecture*](https://arxiv.org/abs/2306.12576v1), arXiv:2306.12576v1, §1, Definitions 2 and 3 and the uniform setting, p. 1. Their threshold is for nontrivial increasing families; the definition above extends it to all families.
