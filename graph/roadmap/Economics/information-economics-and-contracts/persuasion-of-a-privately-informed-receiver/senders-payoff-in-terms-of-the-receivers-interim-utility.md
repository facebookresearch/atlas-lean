# The sender's payoff in terms of the receiver's interim utility

In [persuasion of a privately informed receiver](persuasion-mechanisms-for-a-privately-informed-receiver.md), suppose $\rho$ is continuous and $G$ has a continuously differentiable density $g$ on $[0, 1]$. Then for every incentive-compatible persuasion mechanism $\pi$, the Sender's expected utility is

$$
\int_0^1 \big( q_\pi(r) + \rho(r)\, U_\pi(r) \big)\, g(r)\, dr = g(0)\, \mathbb{E}[\omega] + \int_0^1 U_\pi(r)\, I(r)\, dr, \qquad I(r) = g'(r) + \rho(r)\, g(r) .
$$

## Proof sketch

The Sender's interim utility at type $r$ is

$$
\int (1 + \rho(r)(\omega - r))\pi(\omega, r)\, dF(\omega) = q_\pi(r) + \rho(r) U_\pi(r).
$$

By [the characterization of incentive compatibility](incentive-compatible-persuasion-mechanisms.md), $U_\pi$ is absolutely continuous with $U_\pi' = -q_\pi$ almost everywhere, $U_\pi(1) = 0$ and $U_\pi(0) = \mathbb{E}[\omega]$, so integration by parts gives

$$
\int_0^1 q_\pi g = -\int_0^1 U_\pi' g = g(0)\mathbb{E}[\omega] + \int_0^1 U_\pi g'.
$$

## Depends on

- [Persuasion mechanisms for a privately informed receiver](persuasion-mechanisms-for-a-privately-informed-receiver.md)

## Proof depends on

- [Incentive-compatible persuasion mechanisms](incentive-compatible-persuasion-mechanisms.md)

## Sources

- A. Kolotilin, T. Mylovanov, A. Zapechelnyuk and M. Li, "Persuasion of a privately informed receiver", *Econometrica* 85(6) (2017), 1949–1964, <https://doi.org/10.3982/ECTA13251>: Section 4, the interim utility (7) and Lemma 2 with its proof. Read in the published version.
