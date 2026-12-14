# The radius of convergence of a re-centred power series

Let $\Bbbk$ be a nontrivially normed field and let $E$ and $F$ be normed spaces over $\Bbbk$; $F$ need not be complete. Let $p=(p_n)_{n\ge 0}$ be a formal multilinear series from $E$ to $F$: each $p_n$ is a continuous $n$-linear map $E^n\to F$, normed by its operator norm $\|p_n\|$. The radius of convergence $R(p)\in[0,\infty]$ of $p$ is the supremum of the real numbers $t\ge 0$ for which $\|p_n\|t^n$ is bounded in $n$.

For $x\in E$, the re-centred series $p^{(x)}=(p^{(x)}_k)_{k\ge 0}$ of $p$ at $x$ is the formal multilinear series whose term of order $k$ is the unconditional sum, taken to be $0$ when the family is not summable,

$$p^{(x)}_k=\sum_{l\ge 0}q_{k,l}(x,\dots,x),\qquad q_{k,l}(x_1,\dots,x_l)(y_1,\dots,y_k)=\sum_{s}p_{k+l}(w_s).$$

Here $s$ runs over the $l$-element subsets of $\{1,\dots,k+l\}$, and the vector $w_s\in E^{k+l}$ has $x_1,\dots,x_l$ in the positions of $s$ and $y_1,\dots,y_k$ in the other positions, each in increasing order.

Then for every $x\in E$,

$$R\bigl(p^{(x)}\bigr)\ge R(p)-\|x\|,$$

where the difference is taken in $[0,\infty]$: it is $\infty$ when $R(p)=\infty$, and $0$ when $\|x\|\ge R(p)$, in which case the inequality says nothing.

## Sources

- Mathlib, `FormalMultilinearSeries.changeOrigin_radius` in `Mathlib.Analysis.Analytic.ChangeOrigin`, at the pinned commit <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ChangeOrigin.lean#L228>, with `FormalMultilinearSeries.changeOrigin` defined in the same file.
