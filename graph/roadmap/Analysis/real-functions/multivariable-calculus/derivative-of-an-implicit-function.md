# Derivative of the implicit function of a $C^n$ map

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $E_1$, $E_2$ and $F$ be Banach spaces over $\mathbb K$, let $u=(u_1,u_2)\in E_1\times E_2$, and let $f:E_1\times E_2\to F$ be of class $C^n$ at $u$ for some $n\ge1$, where $n$ is a natural number, $\infty$ or $\omega$ (analytic). Write $\partial_1f(u)=Df(u)(\,\cdot\,,0):E_1\to F$ and $\partial_2f(u)=Df(u)(0,\,\cdot\,):E_2\to F$ for the partial derivatives, and suppose that $\partial_2f(u)$ is invertible, with continuous inverse. Let $\psi:E_1\to E_2$ be the implicit function of $f$ at $u$ near $u_1$: $\psi(u_1)=u_2$, $f(x,\psi(x))=f(u)$ for all $x$ near $u_1$, and for $v$ near $u$, $f(v)=f(u)$ exactly when $\psi(v_1)=v_2$. Then $\psi$ is strictly differentiable at $u_1$ with derivative

$$
D\psi(u_1)=-\,\partial_2f(u)^{-1}\circ\partial_1f(u):
$$

that is, $\psi(y)-\psi(z)-D\psi(u_1)(y-z)=o(\lVert y-z\rVert)$ as $y$ and $z$ both tend to $u_1$.

## Sources

- [Mathlib, `ContDiffAt.hasStrictFDerivAt_implicitFunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L83 "ContDiffAt.hasStrictFDerivAt_implicitFunction"), for the implicit function [`ContDiffAt.implicitFunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L55 "ContDiffAt.implicitFunction") with its properties [`ContDiffAt.implicitFunction_apply_self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L67 "ContDiffAt.implicitFunction_apply_self"), [`ContDiffAt.eventually_apply_implicitFunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L73 "ContDiffAt.eventually_apply_implicitFunction") and [`ContDiffAt.eventually_apply_eq_iff_implicitFunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L78 "ContDiffAt.eventually_apply_eq_iff_implicitFunction").
