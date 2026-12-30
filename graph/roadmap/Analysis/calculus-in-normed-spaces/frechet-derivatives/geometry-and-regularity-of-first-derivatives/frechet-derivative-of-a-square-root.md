# Fréchet derivative of a square root

Let $E$ be a real normed vector space and $f:E\to\mathbb R$. Suppose $f$ has [Fréchet derivative](../derivative-at-a-point.md) $L:E\to\mathbb R$ at $x\in E$, where $L$ is continuous and linear. Assume $f(x)\ne 0$.

Use the [real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md), extended by zero on negative arguments, and the convention $a/0=0$. Then $y\mapsto\sqrt{f(y)}$ has Fréchet derivative at $x$ given by

$$
h\longmapsto\frac{1}{2\sqrt{f(x)}}\,L(h).
$$

This includes $f(x)<0$, when the derivative is zero.

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`HasFDerivAt.sqrt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Sqrt.lean#L104-L111), with [the negative-input case](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Sqrt.lean#L47-L54).
- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`HasFDerivAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Defs.lean#L119-L123) and [`Real.sqrt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L106-L112).
