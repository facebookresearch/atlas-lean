# Joint regularity of a series with summable derivative bounds

Let $K$ be a nontrivially normed field admitting a compatible real or complex structure, that is, a normed field copy of $\mathbb R$ or $\mathbb C$. Let $E$ be a normed vector space and $F$ a Banach space over $K$. Let $I$ be any index set, possibly empty, and take $N\in\{0,1,2,\ldots\}\cup\{\infty\}$. For each $i\in I$ let $f_i:E\to F$ be of class $C^N$ over $K$.

Suppose that for every nonnegative integer $k\le N$ there are real bounds $v_{k,i}$ summable over $i\in I$ such that

$$
\|D^k f_i(x)\|\le v_{k,i}\qquad(i\in I,\ x\in E).
$$

Here $D^k$ denotes the iterated Fréchet derivative over $K$ with its multilinear operator norm. At order zero the bound is on $\|f_i(x)\|$. For $N=\infty$ every finite order is included. Sums over $I$ use convergence of the net of finite subsums, with empty sum zero.

Then the function $x\mapsto\sum_{i\in I}f_i(x)$ is of class $C^N$ over $K$ on $E$.

## Sources

- Mathlib, [`contDiff_tsum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/SmoothSeries.lean#L225-L227 "contDiff_tsum"). The field hypothesis is [`IsRCLikeNormedField`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/RCLike/Basic.lean#L1318-L1319).
