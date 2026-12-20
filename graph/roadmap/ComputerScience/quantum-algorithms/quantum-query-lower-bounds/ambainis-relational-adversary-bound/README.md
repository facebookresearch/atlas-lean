# Ambainis relational adversary bound

Let a total Boolean function on $N\ge 1$ bits take opposite values on two nonempty sets of inputs. Relate inputs across the two sets. Suppose each input on the first side has at least $m$ neighbors and each on the second at least $m'$. At any one bit position, suppose at most $\ell$ neighbors of a first-side input and at most $\ell'$ neighbors of a second-side input differ from it there. For positive parameters and any fixed error bound $0\le\varepsilon<1/2$, computing the function takes $\Omega(\sqrt{mm'/(\ell\ell')})$ quantum bit queries in the worst case, with a constant depending only on $\varepsilon$.

## Idea

For the OR function, relate the all-zero input to each string with exactly one $1$. There are $N$ ways to change the answer, but at each position only one neighbor differs from the all-zero input. Here $m=N$ and $m'=\ell=\ell'=1$, giving the $\Omega(\sqrt N)$ lower bound. More generally, the algorithm starts in the same state on every input. To output different answers reliably, it must reduce the overlaps between states on related inputs; a single query can change only so much of their sum.

## Statements

- [Ambainis adversary bound for bit queries](query-lower-bound.md)
- [Degree and disagreement bounds for an adversary relation](relation-parameters.md)
- [Counting pairs in an adversary relation](pair-count.md)
- [Sum of state overlaps on an adversary relation](overlap-sum.md)
- [Disagreement amplitudes at one coordinate](disagreement-amplitudes.md)
- [Change in the overlap sum under one query](one-query-change.md)

## Sources

- A. Ambainis, [*Quantum lower bounds by quantum arguments*](https://doi.org/10.1006/jcss.2002.1826), *Journal of Computer and System Sciences* 64 (2002), 750–767; [arXiv:quant-ph/0002066v1](https://arxiv.org/pdf/quant-ph/0002066v1), §5.1, Theorem 2.
- R. de Wolf, [*Quantum Computing: Lecture Notes*](https://arxiv.org/pdf/1907.09415v6), §11.3, pp. 93–94 (overlap sum and the OR example following (11.1)).
