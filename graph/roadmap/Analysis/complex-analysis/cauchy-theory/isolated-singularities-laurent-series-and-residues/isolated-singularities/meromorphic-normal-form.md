# Meromorphic functions in normal form

Let $\mathbb K$ be a nontrivially normed field, $E$ a normed vector space over $\mathbb K$, $f:\mathbb K\to E$, $x\in\mathbb K$ and $U\subseteq\mathbb K$. The function $f$ is **meromorphic in normal form at $x$** if either $f$ vanishes on a neighbourhood of $x$, or there are an integer $n$ and a function $g:\mathbb K\to E$, analytic at $x$ with $g(x)\ne0$, such that $f(z)=(z-x)^n\,g(z)$ for all $z$ in a neighbourhood of $x$, the point $x$ included. Here $0^n=0$ for $n<0$, so $f(x)=0$ whenever $n\ne0$: at a pole the function takes the value $0$. The function $f$ is **meromorphic in normal form on $U$** if it is meromorphic in normal form at every point of $U$; the set $U$ need not be open.

## Sources

- [Mathlib, `MeromorphicNFAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/NormalForm.lean#L51 "MeromorphicNFAt") and [`MeromorphicNFOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/NormalForm.lean#L632 "MeromorphicNFOn").
