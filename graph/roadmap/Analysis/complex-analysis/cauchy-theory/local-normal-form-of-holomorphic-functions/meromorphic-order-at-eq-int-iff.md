# Integer order of a meromorphic function as a local factorisation

Let $\mathbb{K}$ be a nontrivially normed field, $E$ a normed space over $\mathbb{K}$, $f \colon
\mathbb{K} \to E$ a function meromorphic at a point $x \in \mathbb{K}$, and $n \in \mathbb{Z}$. Then
the [order](meromorphic-order-at.md) of $f$ at $x$ equals $n$ if and only if there is a function $g
\colon \mathbb{K} \to E$, analytic at $x$ with $g(x) \ne 0$, such that

$$f(z) = (z - x)^n g(z)$$

for every $z \ne x$ in some neighbourhood of $x$. The value $f(x)$ plays no role.

## Sources

- Mathlib, `meromorphicOrderAt_eq_int_iff` in `Mathlib.Analysis.Meromorphic.Order`, at the pinned
  commit
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L95-L98>.
