# Degree and disagreement bounds for an adversary relation

Let $N\ge 1$ be an integer, $f:\{0,1\}^N\to\{0,1\}$, and let $X\subseteq f^{-1}(0)$ and $Y\subseteq f^{-1}(1)$ be nonempty. A relation $R\subseteq X\times Y$ satisfies the degree and disagreement bounds $(m,m',\ell,\ell')$, for positive real numbers $m,m',\ell,\ell'$, when all four conditions hold:

1. For each $x\in X$, at least $m$ distinct $y\in Y$ satisfy $(x,y)\in R$.
2. For each $y\in Y$, at least $m'$ distinct $x\in X$ satisfy $(x,y)\in R$.
3. For each $x\in X$ and each $i\in\{1,\ldots,N\}$, at most $\ell$ of its neighbors $y$ satisfy $x_i\ne y_i$.
4. For each $y\in Y$ and each $i\in\{1,\ldots,N\}$, at most $\ell'$ of its neighbors $x$ satisfy $x_i\ne y_i$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Ambainis, [*Quantum lower bounds by quantum arguments*](https://doi.org/10.1006/jcss.2002.1826), *J. Comput. System Sci.* 64 (2002), 750–767; [arXiv:quant-ph/0002066v1](https://arxiv.org/pdf/quant-ph/0002066v1), §5.1, Theorem 2, hypotheses 1–4 (Boolean case).
