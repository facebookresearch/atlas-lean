# Market size changes only the mass of firms in the Melitz model

In the [industry equilibrium with heterogeneous firms](melitz-industry-model.md) of a closed economy, let $\varphi^*$ be the [unique survival cutoff](unique-survival-cutoff.md), and let the sector's revenue equal its expenditure, $R = X$.

**Theorem.**

1. Average profit and revenue of active firms are $\bar\pi/w = f_E/(1 - G(\varphi^*))$ and $\bar r/w = \sigma(\bar\pi/w + f)$, aggregate profit equals aggregate entry cost, $\Pi = w M_E f_E$, and hence $R/w = L$.
2. The mass of active firms is

    $$M = \frac{R}{\bar r} = \frac{L}{\sigma\bigl[f_E/(1 - G(\varphi^*)) + f\bigr]},$$

    and $M_E = M/(1 - G(\varphi^*))$: a larger market (larger $L = X/w$) raises the masses of active firms and of entrants in proportion and leaves the cutoff and the distributions of firm prices, sizes and profits unchanged.

3. With average productivity $\tilde\varphi$ defined by

    $$\tilde\varphi^{\sigma-1} = \int_{\varphi^*}^\infty \varphi^{\sigma - 1} dG(\varphi)/(1 - G(\varphi^*)),$$

    the CES quantity and price indices equal $M^{\sigma/(\sigma-1)} q(\tilde\varphi)$ and $M^{1/(1-\sigma)} p(\tilde\varphi)$: those of $M$ identical firms of productivity $\tilde\varphi$.

**Proof (following the chapter).** Free entry and $\pi(\varphi) = 0$ for $\varphi < \varphi^*$ give $\int_{\varphi^*}^\infty \pi \, dG = w f_E$, so active firms earn on average $\bar\pi = w f_E/(1 - G(\varphi^*))$; each active firm has $\pi(\varphi) = r(\varphi)/\sigma - wf$, so $\bar r = \sigma(\bar\pi + wf)$. Aggregate profit is $\Pi = M\bar\pi = [1 - G(\varphi^*)]M_E\bar\pi = wM_E f_E$, and factor-market clearing $L = (R - \Pi)/w + M_E f_E$ gives $R = wL$; then $M = R/\bar r$. For part 3, $p(\varphi)^{1-\sigma}$ is proportional to $\varphi^{\sigma-1}$, so

$$P^{1-\sigma} = M\int_{\varphi^*}^\infty p(\varphi)^{1-\sigma} dG(\varphi)/(1 - G(\varphi^*)) = M p(\tilde\varphi)^{1-\sigma},$$

and similarly for the quantity index.

## Depends on

- [Industry equilibrium with heterogeneous firms (Melitz model)](melitz-industry-model.md)
- [Unique survival cutoff in the Melitz model](unique-survival-cutoff.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- M. J. Melitz and S. J. Redding, "Heterogeneous firms and trade", in G. Gopinath, E. Helpman and K. Rogoff (eds.), *Handbook of International Economics*, Vol. 4, Elsevier, 2014, pp. 1–54, <https://doi.org/10.1016/B978-0-444-54314-1.00001-X> (read in the authors' copy of the typeset chapter): Section 4.1 (average profits and revenues, the average productivity $\tilde\varphi$, the representative-firm equivalence, factor-market clearing and the independence of firm selection from market size) and Section 4.2 (the mass of firms $M_j = \beta_j \bar L/(\sigma[f_{Ej}/(1 - G(\varphi^*_j)) + f_j])$).
- The model on this page is the survey chapter's restatement, not the original definitions of Melitz (2003), whose published version was not read.
- M. J. Melitz, "The impact of trade on intra-industry reallocations and aggregate industry productivity", *Econometrica* 71(6):1695–1725, 2003, <https://doi.org/10.1111/1468-0262.00467> (the original model)
