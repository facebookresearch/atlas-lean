# Summing a re-centred power series

Let $\Bbbk$ be a nontrivially normed field, let $E$ be a normed space over $\Bbbk$ and let $F$ be a complete normed space over $\Bbbk$. Let $p=(p_n)_{n\ge 0}$ be a formal multilinear series from $E$ to $F$: each $p_n$ is a continuous $n$-linear map $E^n\to F$, normed by its operator norm $\|p_n\|$. The radius of convergence $R(p)\in[0,\infty]$ of $p$ is the supremum of the real numbers $t\ge 0$ for which $\|p_n\|t^n$ is bounded in $n$. For $z\in E$, write

$$S_p(z)=\sum_{n\ge 0}p_n(z,\dots,z),$$

an unconditional sum, taken to be $0$ when the family is not summable.

For $x\in E$, the re-centred series $p^{(x)}=(p^{(x)}_k)_{k\ge 0}$ of $p$ at $x$ is the formal multilinear series whose term of order $k$ is the unconditional sum, taken to be $0$ when the family is not summable,

$$p^{(x)}_k=\sum_{l\ge 0}q_{k,l}(x,\dots,x),\qquad q_{k,l}(x_1,\dots,x_l)(y_1,\dots,y_k)=\sum_{s}p_{k+l}(w_s).$$

Here $s$ runs over the $l$-element subsets of $\{1,\dots,k+l\}$, and the vector $w_s\in E^{k+l}$ has $x_1,\dots,x_l$ in the positions of $s$ and $y_1,\dots,y_k$ in the other positions, each in increasing order.

If $x,y\in E$ satisfy $\|x\|+\|y\|<R(p)$, then

$$S_{p^{(x)}}(y)=S_p(x+y).$$

## Sources

- Mathlib, `FormalMultilinearSeries.changeOrigin_eval` in `Mathlib.Analysis.Analytic.ChangeOrigin`, at the pinned commit <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ChangeOrigin.lean#L272-L273>, with `FormalMultilinearSeries.changeOrigin` defined in the same file and `FormalMultilinearSeries.sum` in `Mathlib.Analysis.Analytic.ConvergenceRadius`.
