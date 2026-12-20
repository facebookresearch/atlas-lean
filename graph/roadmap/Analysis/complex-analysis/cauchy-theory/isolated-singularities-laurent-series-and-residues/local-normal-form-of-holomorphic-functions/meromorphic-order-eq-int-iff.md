# Order of a meromorphic function as a local factorisation

Let $\mathbb K$ be a nontrivially normed field, let $E$ be a normed vector space over $\mathbb K$, and let $f\colon\mathbb K\to E$ be meromorphic at a point $x\in\mathbb K$: for some integer $k\ge 0$ the function $z\mapsto(z-x)^k f(z)$ is analytic at $x$. The value $f(x)$ plays no part in what follows. For such a $k$, chosen once and for all, the order of $f$ at $x$ is

$$\operatorname{ord}_x f=\operatorname{ord}_x\bigl((z-x)^k f(z)\bigr)-k\in\mathbb Z\cup\{\infty\},$$

where the order on the right is the order of vanishing of an analytic function, in $\{0,1,2,\dots\}\cup\{\infty\}$, and $\infty-k=\infty$. Products such as $(z-x)^k f(z)$ are scalar multiples of vectors of $E$.

For every integer $n$, $\operatorname{ord}_x f=n$ if and only if there is a function $g\colon\mathbb K\to E$, analytic at $x$ with $g(x)\ne 0$, such that $f(z)=(z-x)^n\,g(z)$ for all $z\ne x$ in some neighbourhood of $x$, the power $(z-x)^n$ being an integer power of the nonzero element $z-x$.

## Sources

- Mathlib, `meromorphicOrderAt_eq_int_iff` in `Mathlib.Analysis.Meromorphic.Order`, with the order
  `meromorphicOrderAt` defined in the same file and `MeromorphicAt` in `Mathlib.Analysis.Meromorphic.Basic`, at the
  pinned commit
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L95-L98>.
