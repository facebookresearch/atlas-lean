
# Two-location planning problem with two applications

A unit measure of workers and a measure $v > 0$ of firms meet in a static market. A fraction $g_1 \ge 0$ of workers sends one application and a fraction $g_2 > 0$ sends two. Applications go to *locations*, sets of firms among which applications are spread at random, so a firm at a location with $\mu$ effective applications per firm hires with probability $1 - e^{-\mu}$. A firm hires a worker only if the worker does not accept an offer from a higher location; an application is *effective* if its sender has no such offer.

In the two-location plan, single applications and the low applications of workers who apply twice go to location 1, and high applications go to location 2. A fraction $r \in (0, 1)$ of firms sits at location 2. The effective queue lengths are

$$\mu_2 = \frac{g_2}{v r}, \qquad \mu_1 = \frac{g_1 + g_2 - g_2\, p_2}{v (1 - r)}, \qquad p_2 = \frac{1 - e^{-\mu_2}}{\mu_2},$$

where $p_2$ is the probability that a high application yields an offer. Output is

$$\tilde M(r) = (1 - r)\, v\, (1 - e^{-\mu_1}) + r\, v\, (1 - e^{-\mu_2}).$$

Write $h(\mu) = 1 - e^{-\mu} - \mu e^{-\mu}$, the probability that an additional firm at a location with queue length $\mu$ creates a match net of the one it takes from other firms there.

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of real functions; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- P. Kircher, "Efficiency of simultaneous search", *Journal of Political Economy* 117(5):861–913, 2009, <https://doi.org/10.1086/644791> (version read: the typeset journal article): Section II (the environment, locations, the effective queue lengths (2)–(5), and the planner's objective (6)) and Section III (the two-location problem (7)).
