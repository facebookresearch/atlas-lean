# Popoviciu's inequality for bounded random variables

Let $\mu$ be a probability measure on a measurable space $\Omega$, and let $a,b\in\mathbb R$.
Suppose $Z:\Omega\to\mathbb R$ agrees $\mu$-almost everywhere with a measurable function and
$a\le Z\le b$ holds $\mu$-almost everywhere. Then

$$
\operatorname{Var}_\mu(Z)\le \left(\frac{b-a}{2}\right)^2,
$$

where the variance is the mean squared deviation from $\int Z\,d\mu$.

## Sources

- Mathlib, [`ProbabilityTheory.variance_le_sq_of_bounded`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/Variance.lean#L501-L507).
