# Integral of the inverse hyperbolic cosine at a linear onset

Let $r>0$ and $a>0$ be real. Let $f:[0,r]\to[1,\infty)$ be continuous, with $f(0)=1$ and

$$
\lim_{t\downarrow 0}\frac{f(t)-1}{t}=a.
$$

For $y\ge 1$ write $\operatorname{arcosh} y=\log(y+\sqrt{y^2-1})$. Then the integral with respect to Lebesgue measure satisfies

$$
\lim_{h\downarrow 0}\frac{1}{h^{3/2}}\int_0^h \operatorname{arcosh}(f(t))\,dt
=\frac{2}{3}\sqrt{2a},\qquad 0<h\le r.
$$

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [The preimage criterion for filter limits](../../../../Order/filters/filter-bases/the-preimage-criterion-for-filter-limits/the-preimage-criterion-for-filter-limits.md)
- [Real logarithm](../exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Real power of a real number](../exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Hyperbolic sine of the inverse hyperbolic cosine](hyperbolic-sine-of-the-inverse-hyperbolic-cosine.md)
- [Complex hyperbolic sine](../exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md)
- [The complex exponential is holomorphic and equal to its own derivative](../exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Strict comparison of interval integrals](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/strict-comparison-of-interval-integrals.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Square-root bounds for the inverse hyperbolic cosine at one](square-root-bounds-for-arcosh-at-one.md)
- Continuous functions on a compact interval are interval-integrable. For $t>0$ the derivative of $\frac{2}{3}t^{3/2}$ is $\sqrt{t}$, and this primitive is continuous at zero.
- A positive right limit gives eventual positivity. Products of functions with finite right limits have the product of the limits as right limit.

## Expansion

Set $x=f(t)-1$. Use the positive limit of $x/t$ to justify division by $\sqrt{x}$ for small positive $t$. Compare the integrand with constant multiples of $\sqrt t$ on the whole shrinking interval before dividing the integrals by $h^{3/2}$.

## Sources

- The integral limit is derived here. Mathlib, [`Real.arcosh`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Arcosh.lean#L61-L62), fixes only the convention for the real inverse hyperbolic cosine.
