# Tail centralities are slopes of GDP asymptotes

In the setting of [left-tail and right-tail centrality](tail-centralities.md), let $\lambda(\theta) = -\beta^{\top}\varphi(\theta)$ be the slope in [log GDP approaches a linear asymptote](log-gdp-approaches-a-linear-asymptote.md).

**Theorem.** For every unit $i$, both tail centralities exist, and

$$\gamma^L_i = -\lambda(-e_i), \qquad \gamma^R_i = \lambda(e_i).$$

**Proof.** Take $\theta = -e_i$ in [log GDP approaches a linear asymptote](log-gdp-approaches-a-linear-asymptote.md): as $t \to \infty$,

$$\mathrm{gdp}(-t e_i) = -\beta^{\top}\mu(-e_i) + \lambda(-e_i)\,t + r(t), \qquad r(t) \to 0.$$

Dividing by $-t$,

$$\frac{\mathrm{gdp}(-t e_i) - \mathrm{gdp}(0)}{-t} = -\lambda(-e_i) + \frac{\beta^{\top}\mu(-e_i) + \mathrm{gdp}(0) - r(t)}{t},$$

and the last term tends to $0$, so $\gamma^L_i$ exists and equals $-\lambda(-e_i)$. The same computation with $\theta = e_i$, divided by $t$, gives $\gamma^R_i = \lambda(e_i)$. ∎

## Depends on

- [Left-tail and right-tail centrality](tail-centralities.md)
- [Log GDP approaches a linear asymptote](log-gdp-approaches-a-linear-asymptote.md)

## Proof depends on

- [Log GDP approaches a linear asymptote](log-gdp-approaches-a-linear-asymptote.md)

## Sources

- I. Dew-Becker, "Tail risk in production networks", *Econometrica* 91(6):2089–2123, 2023, <https://doi.org/10.3982/ECTA21064>: Section 4, Corollary 1, equations (13)–(14). Locators are to the published article: page 2099.
