# Extended variance

Let $\mu$ be a measure on a measurable space $\Omega$ and let $X:\Omega\to\mathbb R$ be
any function. Write $m=\int_\Omega X\,d\mu$ for its
[Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md),
with $m=0$ when $X$ is not integrable. The extended variance of $X$ is the
[lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

$$
\operatorname{Var}^{+}_\mu(X)=\int_\Omega^- |X(\omega)-m|^2\,d\mu(\omega)\in[0,\infty].
$$

There is no division by $\mu(\Omega)$, even when $\mu$ is not a probability measure. An
infinite integral of the squared deviation gives extended variance $\infty$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  [`ProbabilityTheory.evariance`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/Variance.lean#L50-L58)
  and [`MeasureTheory.integral_undef`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L203-L205).
