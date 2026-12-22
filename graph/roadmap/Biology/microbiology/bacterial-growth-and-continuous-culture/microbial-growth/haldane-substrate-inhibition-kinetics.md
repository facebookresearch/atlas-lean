# Peak growth rate and two-root threshold of Haldane substrate inhibition

For the Andrews–Haldane substrate-inhibition rate law $\mu_H(S) = \mu_0 S / (K_S + S + S^2 / K_I)$ with $\mu_0, K_S, K_I > 0$, growth attains a unique strict maximum $\mu_{\mathrm{peak}} = \mu_0 / (1 + 2\sqrt{K_S / K_I})$ at $S_{\mathrm{peak}} = \sqrt{K_S K_I}$ and crosses every dilution rate $D \in (0, \mu_{\mathrm{peak}})$ at exactly two positive substrate levels.

**Setting.** Fix positive kinetic parameters $\mu_0, K_S, K_I > 0$ and define the **Andrews–Haldane specific growth rate** on $S \ge 0$ by

$$\mu_H(S) = \frac{\mu_0\, S}{K_S + S + S^2 / K_I}.$$

The denominator is strictly positive on $[0, \infty)$, $\mu_H(0) = 0$, and $\lim_{S \to \infty} \mu_H(S) = 0$.

**Theorem (Unimodality and double equilibrium threshold).**

1. **Derivative and unique peak:** For every $S \ge 0$,

$$\mu_H'(S) = \frac{\mu_0\, (K_S - S^2 / K_I)}{(K_S + S + S^2 / K_I)^2},$$

so $\mu_H$ is strictly increasing on $[0, S_{\mathrm{peak}}]$, strictly decreasing on $[S_{\mathrm{peak}}, \infty)$, and attains its unique global maximum at

$$S_{\mathrm{peak}} = \sqrt{K_S K_I}, \qquad \mu_{\mathrm{peak}} = \mu_H(S_{\mathrm{peak}}) = \frac{\mu_0}{1 + 2\sqrt{K_S / K_I}}.$$

2. **Root multiplicity for $\mu_H(S) = D$:** For $D > 0$, the equation $\mu_H(S) = D$ has no positive solution if $D > \mu_{\mathrm{peak}}$, a unique solution $S = S_{\mathrm{peak}}$ if $D = \mu_{\mathrm{peak}}$, and exactly two distinct positive solutions $0 < S_- < S_{\mathrm{peak}} < S_+$ if $0 < D < \mu_{\mathrm{peak}}$, enabling bistability between a stable low-substrate equilibrium and washout in a chemostat when $S_+ < S_{\mathrm{in}}$.

## Depends on

- [Monod growth kinetics and batch-culture yield model](monod-growth-and-yield-model.md)
- [Chemostat equilibria and the washout threshold](../../../population-dynamics/species-interactions-and-chemostats/chemostat/chemostat-equilibria-and-washout.md)

## Proof depends on

- [Monod growth kinetics and batch-culture yield model](monod-growth-and-yield-model.md)
- [Chemostat equilibria and the washout threshold](../../../population-dynamics/species-interactions-and-chemostats/chemostat/chemostat-equilibria-and-washout.md)

## Sources

- J. F. Andrews, "A mathematical model for the continuous culture of microorganisms utilizing inhibitory substrates", *Biotechnology and Bioengineering* 10(6) (1968), 707–723, Sec. "Growth Rate Function", Eqs. (1)–(4). <https://doi.org/10.1002/bit.260100602>
- G. J. Butler and G. S. K. Wolkowicz, "A Mathematical Model of the Chemostat with a General Class of Functions Describing Nutrient Uptake", *SIAM Journal on Applied Mathematics* 45(1) (1985), 138–151, Secs. 2–3. <https://doi.org/10.1137/0145006>
- H. L. Smith and P. Waltman, *The Theory of the Chemostat: Dynamics of Microbial Competition*, Cambridge University Press (1995), Ch. 2 (The General Chemostat: non-monotone uptake). <https://doi.org/10.1017/cbo9780511530043>
