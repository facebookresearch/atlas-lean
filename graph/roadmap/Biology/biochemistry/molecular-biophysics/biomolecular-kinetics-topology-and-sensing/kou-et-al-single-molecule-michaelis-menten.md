# Kou-Cherayil-Min-English-Xie theorem: single-molecule enzyme turnover obeys a Michaelis-Menten law despite dynamic disorder

The mean waiting time between turnovers of a single enzyme obeys a Michaelis-Menten law in the substrate concentration, even when conformational fluctuations make the waiting-time distribution non-exponential, under the source's quasi-static conditions.

Let a single enzyme bind substrate at rate $k_1[S]$, release it at rate $k_{-1}$ and convert it to product at rate $k_2$, all positive, with substrate concentration $[S]$ constant. Let $\tau$ be the waiting time between consecutive turnovers. In the presence of slow conformational fluctuations, let the rates depend on the conformation and assume the source's quasi-static condition (fluctuations slow compared with turnover) or fluctuations affecting only $k_2$ in the source's sense, with effective constants $k_2^{\mathrm{eff}}$ and $K_M^{\mathrm{eff}}$ defined there.

**Theorem (Kou, Cherayil, Min, English and Xie, 2005).** Under the hypotheses above, without fluctuations the turnover rate satisfies the classical law below with $K_M=(k_{-1}+k_2)/k_1$, and under the quasi-static condition the same hyperbolic dependence holds with effective constants, although the distribution of $\tau$ is in general multiexponential:

$$
\frac{1}{\langle\tau\rangle}=\frac{k_2[S]}{[S]+K_M}\qquad\Bigl(\text{resp.}\ \frac{k_2^{\mathrm{eff}}[S]}{[S]+K_M^{\mathrm{eff}}}\Bigr).
$$

The turnover rate $1/\langle\tau\rangle$ equals the long-run number of turnovers per unit time by the elementary renewal theorem; dynamic disorder shows up instead in the randomness parameter and the shape of the waiting-time distribution.

## Depends on

None.

## Proof depends on

- [Elementary renewal theorem](../../../../Probability/point-processes/renewal-processes/elementary-renewal-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Single-enzyme turnover as a renewal process and the waiting-time distribution.
2. Mean waiting time by first-step analysis of the enzyme states.
3. Effect of conformational dynamics and the quasi-static condition.
4. Turnover rate via the renewal theorem; signatures of dynamic disorder.

## Sources

- [S. C. Kou, B. J. Cherayil, W. Min, B. P. English and X. S. Xie, *Single-molecule Michaelis-Menten equations*, Journal of Physical Chemistry B 109(41) (2005), 19068-19081.](https://doi.org/10.1021/jp051490q)
