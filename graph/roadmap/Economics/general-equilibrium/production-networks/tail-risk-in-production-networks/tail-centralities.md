# Left-tail and right-tail centrality

In the setting of [log GDP approaches a linear asymptote](log-gdp-approaches-a-linear-asymptote.md), let $e_i \in \mathbb{R}^N$ be the vector with $1$ in coordinate $i$ and $0$ elsewhere, and measure log productivities from the point $z = 0$. The *left-tail centrality* of unit $i$ is

$$\gamma^L_i = \lim_{t\to\infty} \frac{\mathrm{gdp}(-t e_i) - \mathrm{gdp}(0)}{-t},$$

the limit of the change in log GDP per unit change in $z_i$ as $z_i \to -\infty$ with the other log productivities at $0$, and its *right-tail centrality* is

$$\gamma^R_i = \lim_{t\to\infty} \frac{\mathrm{gdp}(t e_i) - \mathrm{gdp}(0)}{t},$$

each defined when the limit exists.

## Depends on

- [Log GDP approaches a linear asymptote](log-gdp-approaches-a-linear-asymptote.md)

## Proof depends on

None.

## Sources

- I. Dew-Becker, "Tail risk in production networks", *Econometrica* 91(6):2089–2123, 2023, <https://doi.org/10.3982/ECTA21064>: Section 4, the definition of tail centralities, equation (11) and the sentence after (12). Locators are to the published article: page 2098–2099.
