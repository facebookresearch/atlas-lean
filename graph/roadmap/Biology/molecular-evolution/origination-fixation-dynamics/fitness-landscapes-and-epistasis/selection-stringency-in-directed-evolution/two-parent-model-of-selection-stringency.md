# Two-parent model of selection stringency

**Definition.** Let $n$ and $n_{\mathrm{low}}$ be nonnegative integers, $\Delta x\in\mathbb R$, and $Y_i:\Omega\to\mathbb R$ for $0\le i<n$, on any set $\Omega$. At $\omega\in\Omega$ define

$$
M(\omega)=\max_{0\le i<n}\bigl(Y_i(\omega)-\Delta x\,[i<n_{\mathrm{low}}]\bigr),
$$

where $[i<n_{\mathrm{low}}]$ is $1$ if the inequality holds and $0$ otherwise. The empty maximum is $0$. There is no restriction $n_{\mathrm{low}}\le n$; when $n_{\mathrm{low}}\ge n$, the shift applies to every term. No measure, measurability or sign assumption enters the definition.

In the source's two-parent interpretation, $\Delta x>0$ is a baseline difference and $n_{\mathrm{low}}\le n$ counts the terms assigned the lower baseline. The formal definition permits arbitrary real shifts and effects.

## Related topics

- [Law of the maximum fitness](../../max-fitness-law-and-stringency.md): under the stated independence and positive-rate exponential hypotheses, the law of the maximum is expressed by the product of the coordinate distribution functions evaluated at the shifted cutoffs.
- [The coordinates under the product measure of the fitness effects](../../effect-law-coords.md): with positive rates, the coordinate projections under the product probability measure have the designated exponential laws and are independent.

## Sources

- B. A. Alpay and M. M. Desai, "Effects of selection stringency on the outcomes of directed evolution", PLoS ONE 19 (2024), e0311438, Results ("Diversification can help explore heterogeneous DFEs") and Methods ("Two-parent model", "k-parent model", "k-parent inheritance model"), <https://doi.org/10.1371/journal.pone.0311438>, PMCID PMC11472920.
