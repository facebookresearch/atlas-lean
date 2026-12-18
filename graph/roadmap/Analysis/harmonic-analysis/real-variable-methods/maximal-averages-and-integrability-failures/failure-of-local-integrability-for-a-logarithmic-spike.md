# Failure of local integrability for a logarithmic spike

On $\mathbb R$, set $f(t)=1/[t(\log t)^2]$ for $0<t<1/2$ and set it equal to zero otherwise. This is an $L^1(\mathbb R)$ function, but its centered maximal function is not even locally integrable. In fact, for $0<x<1/2$ the supremum $Mf(x)=\sup_{r>0}(2r)^{-1}\int_{x-r}^{x+r}|f(t)|\,dt$ satisfies

$$
Mf(x)\ \ge\ -\frac{1}{2x\log x}.
$$

The positive lower bound has infinite integral near zero.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the input is absolutely integrable, while the output fails to be integrable on a compact neighborhood of zero.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): the centered interval of radius $r$ has length $2r$.
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/real-logarithm/log.md): the formula on the positive half interval uses the natural logarithm.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the proof evaluates the integral of $f$ between zero and $x\le 1/2$ with the primitive $-1/\log t$ and a limit at zero. In particular the input has finite total integral.
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): in the supremum use radius $x$, so the interval is $(0,2x)$. Its input mass is at least the integral on $(0,x)$, yielding the displayed nonintegrable bound.
- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md): putting $x=e^{-s}$ turns the integral of the lower bound over $(0,1/2)$ into $\tfrac12\int_{\log 2}^{\infty}s^{-1}\,ds=\infty$.

## Sources

- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=42), Department of Mathematics, Aalto University, 2026, §2.2, Example 2.12, printed pp. 39–40, for the input, its integral, the centered-interval estimate and the failure of local integrability.
- Pinned Mathlib gives [the derivative of the natural logarithm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean#L53) and [its limit at zero from the right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean#L353), elementary inputs to the improper integral calculation. For the last divergence see [nonintegrability of the reciprocal on a positive ray](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/NonIntegrable.lean#L219-L221).
