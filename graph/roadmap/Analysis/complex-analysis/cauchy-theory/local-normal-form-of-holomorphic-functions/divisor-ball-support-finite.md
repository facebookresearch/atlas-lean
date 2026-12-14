# A meromorphic function has finitely many zeros and poles in an open disc

Let $\mathbb{K}$ be a nontrivially normed field in which closed bounded sets are compact, $E$ a
normed space over $\mathbb{K}$, $c \in \mathbb{K}$, $R$ a real number, and $f \colon \mathbb{K} \to
E$ a function meromorphic at every point of the closed ball $\{z : \lVert z - c \rVert \le R\}$. Let
$B = \{z : \lVert z - c \rVert < R\}$ be the open ball. Then only finitely many $z \in B$ have an
[order](meromorphic-order-at.md) $\operatorname{ord}_z f$ that is neither $0$ nor $\infty$.

In Mathlib's terms, the divisor of $f$ on $B$ has finite support. That divisor sends $z \in B$ to
$\operatorname{ord}_z f$ when this order is an integer and to $0$ when it is $\infty$, and sends
every point outside $B$ to $0$; it is $0$ everywhere when $f$ is not meromorphic at every point of
$B$, which the hypothesis excludes. When $R \le 0$ the open ball is empty and the statement holds
trivially.

## Sources

- Mathlib, `MeromorphicOn.divisor_ball_support_finite` in `Mathlib.Analysis.Meromorphic.Divisor`,
  at the pinned commit
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Divisor.lean#L108-L114>,
  with the divisor `MeromorphicOn.divisor` of
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Divisor.lean#L36-L44>.
