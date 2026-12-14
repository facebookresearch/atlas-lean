# Order of a meromorphic function at a point

Let $\mathbb{K}$ be a nontrivially normed field, $E$ a normed space over $\mathbb{K}$, $f \colon
\mathbb{K} \to E$ a function and $x \in \mathbb{K}$. The order $\operatorname{ord}_x f$ of $f$ at
$x$ is an element of $\mathbb{Z} \cup \{\infty\}$, defined as follows.

- If $f$ is meromorphic at $x$, that is, $z \mapsto (z - x)^N f(z)$ is analytic at $x$ for some
  natural number $N$, fix such an $N$; the value defined below does not depend on that choice.
  Let $a \in \mathbb{N} \cup \{\infty\}$ be the order of vanishing at $x$ of the analytic function
  $h(z) = (z - x)^N f(z)$: $a = \infty$ if $h$ vanishes on a neighbourhood of $x$, and otherwise
  $a$ is the natural number, which is unique, such that $h(z) = (z - x)^a k(z)$ near $x$ for a
  function $k$ analytic at $x$ with $k(x) \ne 0$. Then $\operatorname{ord}_x f = a - N$, where
  $\infty - N = \infty$.
- If $f$ is not meromorphic at $x$, then $\operatorname{ord}_x f = 0$ by convention.

## Sources

- Mathlib, `meromorphicOrderAt` in `Mathlib.Analysis.Meromorphic.Order`, at the pinned commit
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L41-L53>,
  with the order of vanishing `analyticOrderAt` of
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L40-L53>
  and meromorphy `MeromorphicAt` of
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Basic.lean#L33-L37>.
