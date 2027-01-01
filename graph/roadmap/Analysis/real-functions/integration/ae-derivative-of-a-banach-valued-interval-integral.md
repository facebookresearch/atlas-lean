# Almost-everywhere derivative of a Banach-valued interval integral

Let $E$ be a real Banach space, $a,b\in\mathbb R$ and $I=[\min(a,b),\max(a,b)]$.
Suppose $f:\mathbb R\to E$ is Bochner integrable for Lebesgue measure on $(\min(a,b),\max(a,b)]$.
For Lebesgue-almost every $x\in I$, **every** $c\in I$ satisfies

$$
\left.\frac{d}{dy}\right|_{y=x}\int_c^y f(t)\,dt=f(x).
$$

The exceptional set is independent of $c$. This is an ordinary two-sided derivative. The integral is oriented, with $\int_c^y=-\int_y^c$ when $y<c$ and zero at $y=c$; a nonintegrable interval has integral zero by convention. When $a=b$ the almost-everywhere assertion is vacuous.

## Sources

- Mathlib, [`IntervalIntegrable.ae_hasDerivAt_integral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/LebesgueDifferentiationThm.lean#L67-L69).
