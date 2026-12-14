# The coefficients of a re-centred power series are power series in the centre

Let $\Bbbk$ be a nontrivially normed field, let $E$ be a normed space over $\Bbbk$ and let $F$ be a complete normed space over $\Bbbk$. Let $p=(p_n)_{n\ge 0}$ be a formal multilinear series from $E$ to $F$: each $p_n$ is a continuous $n$-linear map $E^n\to F$, normed by its operator norm $\|p_n\|$. The radius of convergence $R(p)\in[0,\infty]$ of $p$ is the supremum of the real numbers $t\ge 0$ for which $\|p_n\|t^n$ is bounded in $n$.

For integers $k,l\ge 0$, let $q_{k,l}$ be the continuous $l$-linear map from $E$ to the space of continuous $k$-linear maps $E^k\to F$, with its operator norm, given by

$$q_{k,l}(x_1,\dots,x_l)(y_1,\dots,y_k)=\sum_{s}p_{k+l}(w_s),$$

where $s$ runs over the $l$-element subsets of $\{1,\dots,k+l\}$ and the vector $w_s\in E^{k+l}$ has $x_1,\dots,x_l$ in the positions of $s$ and $y_1,\dots,y_k$ in the other positions, each in increasing order. For $x\in E$, the re-centred series of $p$ at $x$ has as its term of order $k$ the continuous $k$-linear map

$$p^{(x)}_k=\sum_{l\ge 0}q_{k,l}(x,\dots,x),$$

an unconditional sum, taken to be $0$ when the family is not summable.

Suppose $R(p)>0$ and fix $k\ge 0$. Then the map $x\mapsto p^{(x)}_k$ has the power series $(q_{k,l})_{l\ge 0}$ on the ball $\|x\|<R(p)$ about $0$: the radius of convergence of $(q_{k,l})_{l\ge 0}$ is at least $R(p)$, and for every $x\in E$ with $\|x\|<R(p)$ the series $\sum_{l\ge 0}q_{k,l}(x,\dots,x)$ converges unconditionally to $p^{(x)}_k$.

## Sources

- Mathlib, `FormalMultilinearSeries.hasFPowerSeriesOnBall_changeOrigin` in `Mathlib.Analysis.Analytic.ChangeOrigin`, at the pinned commit <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ChangeOrigin.lean#L266-L269>, with `FormalMultilinearSeries.changeOriginSeriesTerm`, `FormalMultilinearSeries.changeOriginSeries` and `FormalMultilinearSeries.changeOrigin` defined in the same file.
