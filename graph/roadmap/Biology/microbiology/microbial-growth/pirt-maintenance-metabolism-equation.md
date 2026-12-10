# Pirt maintenance metabolism equation and observed growth yield

Pirt's linear maintenance relation partitions specific substrate consumption $q_S(\mu)$ into a growth-associated term $\mu / Y_G$ and a growth-rate-independent maintenance demand $m_s \ge 0$, causing the observed biomass yield $Y_{\mathrm{obs}}(\mu)$ to decline toward zero at slow growth.

**Definition.** Fix true growth yield $Y_G > 0$ (biomass produced per unit substrate devoted to synthesis) and specific maintenance rate $m_s \ge 0$ (substrate consumed per unit biomass per unit time for non-growth maintenance functions).

1. **Pirt specific substrate uptake law:** For specific growth rate $\mu \ge 0$,

$$q_S(\mu) = \frac{\mu}{Y_G} + m_s.$$

2. **Observed (apparent) biomass yield:** For strictly positive specific growth rate $\mu > 0$, the observed yield $Y_{\mathrm{obs}}(\mu) = \mu / q_S(\mu)$ satisfies

$$\frac{1}{Y_{\mathrm{obs}}(\mu)} = \frac{1}{Y_G} + \frac{m_s}{\mu}, \qquad Y_{\mathrm{obs}}(\mu) = \frac{Y_G\, \mu}{\mu + Y_G m_s} \in (0, Y_G].$$

When $m_s = 0$, $Y_{\mathrm{obs}}(\mu) \equiv Y_G$ recovers constant-yield Monod stoichiometry; when $m_s > 0$, $Y_{\mathrm{obs}}(\mu)$ is strictly increasing in $\mu$, tending to $0$ as $\mu \to 0^+$ and to $Y_G$ as $\mu \to \infty$.

## Depends on

- [Monod growth kinetics and batch-culture yield model](monod-growth-and-yield-model.md)

## Proof depends on

None.

## Sources

- S. J. Pirt, "The maintenance energy of bacteria in growing cultures", *Proceedings of the Royal Society of London B* 163(991) (1965), 224–231, Eqs. (1)–(6). <https://doi.org/10.1098/rspb.1965.0069>
