# New Keynesian economy without common knowledge

This page records the economy of the source's Section II: the textbook New Keynesian model in which agents need not share information.

**Consumers.** A unit continuum of consumers $i \in [0, 1]$ has preferences $\sum_{t\ge0}\beta^tU(c_{i,t}, n_{i,t})$ with $\beta \in (0, 1)$ and

$$U(c, n) = \frac{c^{1-1/\sigma}}{1 - 1/\sigma} - \frac{n^{1+\epsilon}}{1 + \epsilon},\qquad \sigma, \epsilon > 0,$$

and the real budget constraint

$$c_{i,t} + s_{i,t} = \frac{R_{t-1}}{\pi_t}s_{i,t-1} + w_{i,t}n_{i,t} + e_{i,t},$$

where $s_{i,t}$ is saving, $R_{t-1}$ the gross nominal rate, $\pi_t = p_t/p_{t-1}$ gross inflation, and $w_{i,t}$ and $e_{i,t}$ the consumer's real wage and dividend.

**Firms.** A unit continuum of monopolists $j \in (1, 2]$ produces varieties with $y^j_t = l^j_t$, and a competitive sector aggregates them with constant elasticity of substitution
$\varsigma > 1$ into aggregate output $y_t$. Each period a randomly selected fraction $\theta \in (0, 1]$ of firms must keep their prices unchanged, and the rest may reset them.

**Auxiliary shocks.** With $w_t$, $e_t$ and $\mu_t$ the average real wage, firm profit and markup, consumer $i$ receives $w_{i,t} = w_t\xi_{i,t}$ and $e_{i,t} = e_t\zeta_{i,t}$, and firm $j$ pays the wage
$w^j_t = w_tu^j_t$ and charges the markup $\mu^j_t = \mu_t\nu^j_t$, where $\xi$, $\zeta$, $u$ and $\nu$ are i.i.d. across agents and time and independent of everything else; the aggregate markup $\mu_t$ is i.i.d.
over time and independent of all other variables.

**Information and equilibrium.** In each period, each consumer privately knows $(w_{i,t}, e_{i,t})$, each firm privately knows $(w^j_t, \mu^j_t)$, and the current interest rate and all current
prices are common knowledge. Common knowledge of the state of nature is not assumed. Equilibrium is rational expectations equilibrium.

The source works with the log-linearization of the model around the zero-inflation steady state with $\beta R = 1$; its auxiliary shocks serve only to keep market
signals from revealing the state. Monetary policy is specified later, in the source's Section V.

## Depends on

None.

## Proof depends on

None.

## Sources

- G.-M. Angeletos and C. Lian, "Forward guidance without common knowledge", *American Economic Review* 108(9):2477–2512, 2018, <https://doi.org/10.1257/aer.20161996>, Section II, equations (1)–(4) and footnotes 7–8 (pp.2482–2485).
