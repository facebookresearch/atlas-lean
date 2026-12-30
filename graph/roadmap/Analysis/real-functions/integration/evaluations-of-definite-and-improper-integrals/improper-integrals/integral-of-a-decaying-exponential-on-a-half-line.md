# Integral of a decaying exponential on a half-line

For real numbers $a<0$ and $c$, the Lebesgue integral of $x\mapsto e^{ax}$ over the open half-line $(c,\infty)$ is

$$
\int_{(c,\infty)} e^{ax}\,dx=-\frac{e^{ac}}{a}.
$$

## Sources

- Mathlib, [`integral_exp_mul_Ioi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean#L108-L113).
