# Maximizing a linear function over an $\ell_1$ ball of probability laws

Let $X$ be a finite nonempty set, let $p$ be a probability law on $X$, let $d\ge0$, and let $u:X\to\mathbb R$. Order the elements as $x_1,\dots,x_N$ with $u(x_1)\ge u(x_2)\ge\dots\ge u(x_N)$; ties may be broken in any way. Let $m=\min\{d/2,\ 1-p(x_1)\}$ and define $q$ by the rule of extended value iteration: start from $p$, add $m$ to the mass of $x_1$, and remove the total mass $m$ from the other states, taking as much as possible from $x_N$, then from $x_{N-1}$, and so on.

1. $q$ is a probability law with $\lVert q-p\rVert_1=2m\le d$.
2. For $1\le j\le N$, $\sum_{l\le j}q(x_l)=\min\bigl\{1,\ \sum_{l\le j}p(x_l)+m\bigr\}$.
3. Every probability law $q'$ on $X$ with $\lVert q'-p\rVert_1\le d$ satisfies $\sum_xq'(x)u(x)\le\sum_xq(x)u(x)$.

So the rule computes $\max\bigl\{\sum_xq'(x)u(x):q'\text{ a probability law},\ \lVert q'-p\rVert_1\le d\bigr\}$, the inner maximum of extended value iteration.

## Depends on

- [UCRL2 and extended value iteration](../ucrl2-and-extended-value-iteration.md), for the rule

## Proof depends on

- [Summation by parts on a finite range](../../../../../../Algebra/big-operators/finite-sums-and-products-in-rings/summation-by-parts-on-a-finite-range/statement.md)

## Expansion

Compare the rule and its optimality with Figure 2 and the text around it in the article cited below.

## Sources

- T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement Learning*, *Journal of Machine Learning Research* 11 (2010), 1563–1600, <https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf>, Section 3.1.2 and Figure 2: background, for the rule.
- The three items and their proofs are derived here.
