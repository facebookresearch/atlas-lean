# Derivative of the real logarithm of a function

Let $f:\mathbb R\to\mathbb R$ have derivative $d$ at $x\in\mathbb R$, with $f(x)\ne0$. Then the function $y\mapsto\log(f(y))$ has derivative

$$
\frac{d}{f(x)}
$$

at $x$. Here $\log$ is the [real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md), defined on negative arguments by $\log z=\log |z|$ and at zero by $\log 0=0$.

## Sources

- [Mathlib, `HasDerivAt.log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean#L113-L116).
