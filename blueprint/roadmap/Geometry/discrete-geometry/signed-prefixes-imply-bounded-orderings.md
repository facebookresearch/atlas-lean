# Signed prefixes imply bounded orderings

Let $x_1,\ldots,x_N$ be an indexed family in a real normed vector space, with $N\geq 1$ and $\sum_{i=1}^N x_i=0$. Fix $B\geq 0$. Suppose that for each permutation $\pi$ of the indices there are signs $\varepsilon_1,\ldots,\varepsilon_N\in\{-1,1\}$ such that

$$
\max_{0\leq k\leq N}\left\|\sum_{i=1}^k \varepsilon_i x_{\pi(i)}\right\|\leq B.
$$

Then there is a permutation $\sigma$ of the indices with

$$
\max_{0\leq k\leq N}\left\|\sum_{i=1}^k x_{\sigma(i)}\right\|\leq B.
$$

## Expansion

Statement prerequisites:

- [Normed vector space](../../Analysis/banach-spaces/normed-spaces/normed-space.md).

## Remarks

Theorem 2.1(b) supplies an ordering whose largest unsigned-prefix norm is no greater than the largest signed-prefix norm for any signing of that order. Apply the hypothesis to that order. Allowing $k=0$ does not change either maximum, since the empty sum has norm zero.

The mechanism in Theorem 2.1(a) and Remark 1 is to place the positive indices first in forward order, followed by the negative indices in reverse order. If $A_k$ and $S_k$ are the unsigned and signed prefixes in the old order, a prefix in the first block is $(A_k+S_k)/2$ for some $k$. In the second block the negative of the unused indices gives the current sum, since the total is zero; it is $-(A_k-S_k)/2$ for some $k$. Starting with an order minimizing the unsigned maximum $M$ therefore gives a new maximum at most $(M+B)/2$, so $M\leq B$ by minimality.

## Sources

- Sergei Chobanyan, Levon Chobanyan, Zaza Gorgadze, and Giorgi Ghlonti, [*An Algorithm for Finding a Near-Optimal Rearrangement in the Steinitz Functional*](https://www.maths.tcd.ie/EMIS/journals/TICMI/vol27_1/3.pdf), Bulletin of TICMI 27(1), 21–27 (2023), Theorem 2.1 and Remark 1, p. 22.
