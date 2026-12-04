
# Marginal output of moving firms between locations

In the [two-location planning problem](two-location-planning-problem-with-two-applications.md), $\tilde M$ is differentiable on $(0, 1)$ and

$$\frac{1}{v}\, \frac{d \tilde M}{d r} = -h(\mu_1) + h(\mu_2)\, \bigl(1 - e^{-\mu_1}\bigr).$$

## Depends on

- [Two-location planning problem with two applications](two-location-planning-problem-with-two-applications.md)

## Proof depends on

The proof is differentiation; it cites no outside theorem.

*Location 2.* $d\mu_2/dr = -\mu_2/r$, so

$$\frac{d}{dr} \bigl[ r (1 - e^{-\mu_2}) \bigr] = 1 - e^{-\mu_2} - \mu_2 e^{-\mu_2} = h(\mu_2).$$

*Location 1.* Write $K = (1 - r)\mu_1 = (g_1 + g_2 - g_2 p_2)/v$. Since $\mu_2^2\, p_2'(\mu_2) = -h(\mu_2)$ and $g_2/(vr) = \mu_2$,

$$K' = -\frac{g_2}{v}\, p_2'(\mu_2)\, \frac{d\mu_2}{dr} = \mu_2^2\, p_2'(\mu_2) = -h(\mu_2).$$

With $\mu_1 = K/(1 - r)$,

$$\frac{d}{dr} \bigl[ (1 - r)(1 - e^{-\mu_1}) \bigr] = -(1 - e^{-\mu_1}) + e^{-\mu_1} (K' + \mu_1) = -h(\mu_1) - e^{-\mu_1} h(\mu_2).$$

Adding the two parts gives the formula.

## Sources
- P. Kircher, "Efficiency of simultaneous search", *Journal of Political Economy* 117(5):861–913, 2009, <https://doi.org/10.1086/644791> (version read: the typeset journal article): Section III, the first-order condition (8) and its derivation in footnote 12. A finite-difference check at $g_1 = 0.3$, $g_2 = 0.5$, $v = 0.9$ agrees with the formula to $10^{-10}$ at $r = 0.2$, $0.4$ and $0.6$.
