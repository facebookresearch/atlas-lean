# Unique survival cutoff in the Melitz model

In the [industry equilibrium with heterogeneous firms](melitz-industry-model.md), define

$$J(\varphi^*) = \int_{\varphi^*}^\infty \Bigl[\Bigl(\frac{\varphi}{\varphi^*}\Bigr)^{\sigma - 1} - 1\Bigr] dG(\varphi) \qquad (\varphi^* > 0).$$

**Theorem.** The zero-profit and free-entry conditions hold if and only if

$$f J(\varphi^*) = f_E \qquad\text{and}\qquad B/w = f (\varphi^*)^{1-\sigma}.$$

$J$ is decreasing, strictly so where $G(\varphi^*) < 1$, with $J(\varphi^*) \to \infty$ as $\varphi^* \to 0$ and $J(\varphi^*) \to 0$ as $\varphi^* \to \infty$; hence there is a unique equilibrium cutoff $\varphi^*$ and a unique market demand $B/w$. Neither depends on the sector's expenditure $X$ or input supply $L$.

**Proof.** The zero-profit condition gives $B/w = f(\varphi^*)^{1-\sigma}$; substituting into free entry gives $f J(\varphi^*) = f_E$. The integrand is nonnegative, continuous and nonincreasing in $\varphi^*$ and tends to $+\infty$ pointwise as $\varphi^* \to 0$, and it is dominated by $(\varphi/\varphi^*)^{\sigma-1}$, whose integral tends to $0$ as $\varphi^* \to \infty$ by integrability; so the limits follow by monotone and dominated convergence, and $f_E > 0$ is attained exactly once.

## Depends on

- [Industry equilibrium with heterogeneous firms (Melitz model)](melitz-industry-model.md)

## Proof depends on

- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Dominated convergence theorem for nonnegative functions](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- M. J. Melitz and S. J. Redding, "Heterogeneous firms and trade", in G. Gopinath, E. Helpman and K. Rogoff (eds.), *Handbook of International Economics*, Vol. 4, Elsevier, 2014, pp. 1–54, <https://doi.org/10.1016/B978-0-444-54314-1.00001-X> (read in the authors' copy of the typeset chapter): Section 4.1, equation (5) and the monotonicity and limit argument after it.
- The model on this page is the survey chapter's restatement, not the original definitions of Melitz (2003), whose published version was not read.
- M. J. Melitz, "The impact of trade on intra-industry reallocations and aggregate industry productivity", *Econometrica* 71(6):1695–1725, 2003, <https://doi.org/10.1111/1468-0262.00467> (the original model)
