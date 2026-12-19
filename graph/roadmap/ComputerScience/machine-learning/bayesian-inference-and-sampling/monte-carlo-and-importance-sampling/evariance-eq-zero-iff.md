# Zero extended variance characterizes equality to the integral

Let $\mu$ be a measure on a measurable space $\Omega$. Suppose $X:\Omega\to\mathbb R$
agrees $\mu$-almost everywhere with a measurable function. Write $m=\int_\Omega X\,d\mu$,
using $m=0$ if $X$ is not integrable. Then the [extended variance](evariance.md) satisfies

$$
\operatorname{Var}^{+}_\mu(X)=0
\quad\Longleftrightarrow\quad
X(\omega)=m\quad\text{for }\mu\text{-almost every }\omega\in\Omega.
$$

Neither finite total mass nor a finite second moment is required.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  [`ProbabilityTheory.evariance_eq_zero_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/Variance.lean#L181-L184),
  with [almost-everywhere measurability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean#L420-L421).
