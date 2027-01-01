# The iterated derivative as a sum over permutations

Let $E$ be a normed space and $F$ a complete normed space over a nontrivially normed field $\mathbb K$. Let $f:E\to F$, $x\in E$, and for each integer $j\ge 0$ let $p_j:E^j\to F$ be continuous and $\mathbb K$-multilinear. Write $R$ for the supremum in $[0,\infty]$ of the real numbers $s\ge 0$ for which the sequence $(\|p_j\|s^j)_{j\ge 0}$ is bounded, using the operator norm.

Suppose $0<r\le R$, allowing $r=\infty$, and that for every $h\in E$ with $\|h\|<r$ the series $\sum_{j\ge 0}p_j(h,\ldots,h)$ converges unconditionally to $f(x+h)$.

For every integer $k\ge 0$ and $v_1,\ldots,v_k\in E$, the $k$th Fréchet derivative satisfies

$$
D^k f(x)(v_1,\ldots,v_k)=\sum_{\sigma\in S_k}p_k(v_{\sigma(1)},\ldots,v_{\sigma(k)}),
$$

where $S_k$ is the permutation group of $\{1,\ldots,k\}$. The sum is not averaged. For $k=0$ there is one permutation of the empty set, and the identity reads $f(x)=p_0()$.

## Sources

- Mathlib, [`HasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/IteratedFDeriv.lean#L228-L233), with [`HasFPowerSeriesOnBall`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Basic.lean#L73-L79) and [`FormalMultilinearSeries.radius`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ConvergenceRadius.lean#L109-L110).
