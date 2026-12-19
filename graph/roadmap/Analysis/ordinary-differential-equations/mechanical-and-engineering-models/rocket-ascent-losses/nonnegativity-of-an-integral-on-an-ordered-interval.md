# Nonnegativity of an integral on an ordered interval

Let $a\le b$ be real, $\mu$ a Borel measure on $\mathbb R$ and $f:\mathbb R\to\mathbb R$. If $f(x)\ge0$ for every $x\in[a,b]$, then

$$
0\le\int_a^b f(x)\,d\mu(x).
$$

The [oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) here uses $(a,b]$, empty if $a=b$. No integrability hypothesis is imposed: a nonintegrable function on this set has set integral zero by convention.

## Sources

- [Mathlib, `intervalIntegral.integral_nonneg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1393-L1394).
