
# The safe location has the shorter queue

In the [two-location planning problem](two-location-planning-problem-with-two-applications.md), at every interior critical point of $\tilde M$, and so at every interior maximizer,

$$h(\mu_1) = h(\mu_2)\, \bigl(1 - e^{-\mu_1}\bigr) \quad \text{and} \quad \mu_1 < \mu_2:$$

jobs at the location receiving the single and low applications are easier to get. Moreover, if firms at the two locations earn $P_1 = h(\mu_1)$ and $P_2 = h(\mu_2)(1 - e^{-\mu_1})$, then profits are equal across the locations exactly at the critical points of $\tilde M$.

## Depends on

- [Marginal output of moving firms between locations](marginal-output-of-moving-firms-between-locations.md)

## Proof depends on

- [Marginal output of moving firms between locations](marginal-output-of-moving-firms-between-locations.md): the derivative of $\tilde M$.

At a critical point the derivative vanishes, which is the first equation and also $P_1 = P_2$. The function $h$ is strictly increasing on $(0, \infty)$, since $h'(\mu) = \mu e^{-\mu} > 0$. Since $0 < 1 - e^{-\mu_1} < 1$ and $h(\mu_2) > 0$, the first equation gives $h(\mu_1) < h(\mu_2)$, hence $\mu_1 < \mu_2$.

## Sources
- P. Kircher, "Efficiency of simultaneous search", *Journal of Political Economy* 117(5):861–913, 2009, <https://doi.org/10.1086/644791> (version read: the typeset journal article): Section III, the discussion after (8), and Section IV, Proposition 3 with the profits (27) and (29) of low- and high-wage firms. This page takes the profit expressions as given; their derivation from equilibrium is part of the source's Proposition 3.
