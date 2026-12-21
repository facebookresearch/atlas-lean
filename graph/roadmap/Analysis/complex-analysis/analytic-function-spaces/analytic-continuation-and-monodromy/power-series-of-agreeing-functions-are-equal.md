# Functions that agree near a point have the same power series there

Let $\mathbb K$ be a nontrivially normed field and let $E$ be a normed space over $\mathbb K$. A *formal multilinear series* $p=(p_n)_{n\ge 0}$ here is a sequence of continuous $n$-linear maps $p_n\colon\mathbb K^n\to E$. It is a *power series of* a function $h\colon\mathbb K\to E$ *at* $x\in\mathbb K$ if there is a radius $\rho>0$, at most the radius of convergence of $p$ (the supremum of the $r\ge 0$ for which $\|p_n\|\,r^n$ is bounded), such that $h(x+y)=\sum_{n\ge 0}p_n(y,\dots,y)$ for every $y\in\mathbb K$ with $|y|<\rho$, the series converging.

Let $f,g\colon\mathbb K\to E$ and $x\in\mathbb K$. Let $p$ be a power series of $f$ at $x$ and $q$ a power series of $g$ at $x$, and suppose $f(z)=g(z)$ for every $z$ in some neighbourhood of $x$. Then $p_n=q_n$ for every $n\ge 0$. Since $p_n(y_1,\dots,y_n)=y_1\cdots y_n\,p_n(1,\dots,1)$, this says that the coefficients $p_n(1,\dots,1)\in E$ and $q_n(1,\dots,1)\in E$ agree.

## Sources

- Mathlib, `HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually` in `Mathlib.Analysis.Analytic.Uniqueness`, at the pinned commit <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Uniqueness.lean#L118-L121>.
