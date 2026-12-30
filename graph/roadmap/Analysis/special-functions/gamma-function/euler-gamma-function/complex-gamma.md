# Euler gamma function of a complex variable

For $s\in\mathbb C$, put $N=\max(0,\lfloor 1-\operatorname{Re}s\rfloor)$, so that $\operatorname{Re}(s+N)>0$. The **gamma function** at $s$ is

$$
\Gamma(s)=\frac{\displaystyle\int_0^\infty e^{-t}t^{s+N-1}\,dt}{\displaystyle\prod_{j=0}^{N-1}(s+j)}.
$$

Here $t^w=\exp(w\log t)$ for $t>0$, with the real logarithm. For $N=0$ the denominator is $1$. Division by zero is defined to give $0$, so at $s=0,-1,-2,\ldots$ the assigned value is $0$.

## Sources

- Mathlib, [`Complex.Gamma`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean#L287-L288 "Complex.Gamma"), the [recursion for the shift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean#L248-L250), [`Complex.GammaIntegral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean#L110-L111 "Complex.GammaIntegral") and [`Complex.Gamma_neg_nat_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean#L344 "Complex.Gamma_neg_nat_eq_zero").
