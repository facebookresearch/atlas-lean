# Change in the overlap sum under one query

Let $f:\{0,1\}^N\to\{0,1\}$ for $N\ge 1$ and let $R\subseteq X\times Y$, where $X\subseteq f^{-1}(0)$ and $Y\subseteq f^{-1}(1)$ are nonempty. Suppose every $x\in X$ has at least $m$ neighbors and every $y\in Y$ at least $m'$. For each bit position, at most $\ell$ neighbors of any $x$ and at most $\ell'$ neighbors of any $y$ differ from it there. All four bounds are positive real numbers.

Consider any $T$-query algorithm using the bit oracle, and let $S_t$ be the sum, over $(x,y)\in R$, of the magnitudes of the inner products of its states on $x$ and $y$ after $t$ queries and the following input-independent unitary. There is a universal constant $C>0$ such that for every $0\le t<T$,

$$
|S_{t+1}-S_t|\le C\,|R|\sqrt{\frac{\ell\ell'}{mm'}}.
$$

## Depends on

- [Degree and disagreement bounds for an adversary relation](relation-parameters.md)
- [Sum of state overlaps on an adversary relation](overlap-sum.md)

## Proof depends on

- [Counting pairs in an adversary relation](pair-count.md)
- [Disagreement amplitudes at one coordinate](disagreement-amplitudes.md)

## Sources

- R. de Wolf, [*Quantum Computing: Lecture Notes*](https://arxiv.org/pdf/1907.09415v6), §11.3, p. 93, the one-query estimate following conditions (i)–(iv).
- A. Ambainis, [*Quantum lower bounds by quantum arguments*](https://doi.org/10.1006/jcss.2002.1826), *J. Comput. System Sci.* 64 (2002), 750–767; [arXiv:quant-ph/0002066v1](https://arxiv.org/pdf/quant-ph/0002066v1), §5.1, proof of Theorem 2, p. 7 (coordinate estimate in the input-register formulation).
