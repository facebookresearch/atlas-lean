# Derivative of an integer power over a normed field

Let $K$ be a nontrivially normed field, $m$ an integer and $x\in K$. Suppose $x\ne0$ or $m\ge0$. The function $t\mapsto t^m$ from $K$ to $K$ has derivative

$$
m x^{m-1}
$$

at $x$, with $m$ in the coefficient interpreted in $K$. The zeroth power is one, including at zero. Negative powers use the reciprocal, with $0^{-1}=0$ by convention. In particular, the formula gives zero for $m=0$ even at $x=0$. For $m<0$ the hypothesis excludes differentiation at zero.

## Sources

- Mathlib, [`hasDerivAt_zpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/ZPow.lean#L62-L64), for the normed-field statement; [`inv_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L225), for the value of the reciprocal at zero.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=31), version 1.10, 5 November 2026, §2.2, Proposition 2.2.5(i), p. 31, for the complex case. Lebl restricts negative powers to the punctured plane and gives the zero derivative of the constant power separately.
