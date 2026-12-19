# Norm of a term of a scalar power series

Let $\mathbb K$ be a nontrivially normed field and let $A$ be a seminormed ring that is a normed algebra over $\mathbb K$ and satisfies $\|1\|=1$. Let $(c_n)_{n\ge 0}$ be a sequence in $\mathbb K$. For $n\ge 0$ let $P_n\colon A^n\to A$ be the continuous $n$-linear map

$$P_n(x_1,\dots,x_n)=c_n\,x_1x_2\cdots x_n,$$

the product taken in this order and read as $c_0\cdot 1$ when $n=0$; the family $(P_n)_{n\ge 0}$ is Mathlib's formal multilinear series of $\sum_n c_nx^n$. Then the operator norm of $P_n$ is $\|P_n\|=\|c_n\|$ for every $n\ge 0$.

## Sources

- Mathlib, `FormalMultilinearSeries.ofScalars_norm` in `Mathlib.Analysis.Analytic.OfScalars`, at the pinned commit <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/OfScalars.lean#L177>, with the series `FormalMultilinearSeries.ofScalars` of the same module <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/OfScalars.lean#L38-L39>.
