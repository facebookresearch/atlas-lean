# Ambainis adversary bound for bit queries

Fix an error bound $0\le\varepsilon<1/2$. Let $N\ge 1$ be an integer, let $f:\{0,1\}^N\to\{0,1\}$ be total, and take nonempty $X\subseteq f^{-1}(0)$ and $Y\subseteq f^{-1}(1)$. Let $R\subseteq X\times Y$ and let $m,m',\ell,\ell'$ be positive reals. Suppose each $x\in X$ has at least $m$ neighbors in $Y$ and each $y\in Y$ at least $m'$ in $X$. For each coordinate $i$, at most $\ell$ neighbors of any fixed $x$ differ from it at $i$, and at most $\ell'$ neighbors of any fixed $y$ differ from it at $i$.

Any quantum bit-query algorithm that outputs $f(x)$ with probability at least $1-\varepsilon$ on every input $x$ uses, in the worst case, at least

$$
c_\varepsilon\sqrt{\frac{mm'}{\ell\ell'}}
$$

queries, for a positive constant $c_\varepsilon$ depending only on $\varepsilon$. A bit query maps a basis state with index $i$, answer bit $b$, and workspace label $w$ to the state with the same $i,w$ and answer bit $b\mathbin{\oplus} x_i$.

## Depends on

- [Degree and disagreement bounds for an adversary relation](relation-parameters.md)
- [Query algorithm](../query-algorithm.md)
- [Bit oracle](../bit-oracle.md)
- [Bounded-error computation](../computes-within.md)

## Proof depends on

- [Unit norm of the final state](../sum-norm-final-amplitudes-sq.md)
- [Final-state overlap for inputs with different answers](../../adversary-output-condition/norm-inner-le-of-ne.md)
- [Change in the overlap sum under one query](one-query-change.md)

## Sources

- A. Ambainis, [*Quantum lower bounds by quantum arguments*](https://doi.org/10.1006/jcss.2002.1826), *J. Comput. System Sci.* 64 (2002), 750–767; [arXiv:quant-ph/0002066v1](https://arxiv.org/pdf/quant-ph/0002066v1), §2 (oracle and error model), §3 (Lemma 1), and §5.1 (Theorem 2 and its proof).
- R. de Wolf, [*Quantum Computing: Lecture Notes*](https://arxiv.org/pdf/1907.09415v6), §11.3, pp. 93–94, bound (11.1) in the overlap formulation.
