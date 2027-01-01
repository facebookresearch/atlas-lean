# Pullback of almost-everywhere equality

Let $X$ and $Y$ be measurable spaces with measures $\mu$ and $\nu$, respectively. Let $T\colon X\to Y$ be quasi-measure-preserving: it agrees $\mu$-almost everywhere with a measurable map, and its pushforward $T_*\mu$ is absolutely continuous with respect to $\nu$.

For any set $Z$ and functions $f,g\colon Y\to Z$, if $f(y)=g(y)$ for $\nu$-almost every $y$, then

$$
f(T(x))=g(T(x))\qquad\text{for }\mu\text{-almost every }x.
$$

No measurability of $f$ or $g$ is required. The measures need not be finite and may be zero.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/QuasiMeasurePreserving.lean#L117-L119 "MeasureTheory.QuasiMeasurePreserving.ae_eq_comp").
