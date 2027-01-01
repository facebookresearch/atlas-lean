# Interval integral of a complex power

Let $a,b\in\mathbb R$ and $r\in\mathbb C$. Suppose either that $\operatorname{Re} r>-1$, or that $r\ne-1$ and the closed interval with endpoints $a,b$ does not contain zero. Then the oriented Lebesgue integral satisfies

$$
\int_a^b x^r\,dx=\frac{b^{r+1}-a^{r+1}}{r+1}.
$$

For a nonzero real base $x$ and complex exponent $w$, use $x^w=\exp(w\operatorname{Log}x)$, with argument $0$ for $x>0$ and $\pi$ for $x<0$. Set $0^0=1$ and $0^w=0$ for $w\ne0$. The integral changes sign on reversing the endpoints and is zero when they coincide.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`integral_cpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L116-L117 "integral_cpow"). For the conventions, see [A single-valued power for complex arguments](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/complex-powers-on-the-principal-branch/a-single-valued-power-for-complex-arguments.md) and [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md).
