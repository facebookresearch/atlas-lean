# Meromorphic functions in normal form

Let $\mathbb{K}$ be a nontrivially normed field, $E$ a normed space over $\mathbb{K}$, $f \colon
\mathbb{K} \to E$ a function and $U \subseteq \mathbb{K}$ a set. The function $f$ is meromorphic in
normal form on $U$ when it is meromorphic in normal form at every point $x \in U$, which means that
one of the following holds:

- $f(z) = 0$ for every $z$ in some neighbourhood of $x$;
- there are an integer $n$ and a function $g \colon \mathbb{K} \to E$, analytic at $x$ with
  $g(x) \ne 0$, such that $f(z) = (z - x)^n g(z)$ for every $z$ in some neighbourhood of $x$, the
  point $x$ included.

Here $(z - x)^n$ is an integer power in $\mathbb{K}$, with the convention $0^n = 0$ for $n < 0$.
So in the second case $f$ is analytic at $x$ when $n \ge 0$, and $f(x) = 0$ when $n < 0$.

## Sources

- Mathlib, `MeromorphicNFOn` in `Mathlib.Analysis.Meromorphic.NormalForm`, with the pointwise
  condition `MeromorphicNFAt`, at the pinned commit
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/NormalForm.lean#L632>
  and
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/NormalForm.lean#L46-L53>.
