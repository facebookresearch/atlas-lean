# Selling information with binary states and actions

In [selling experiments](selling-experiments-to-a-privately-informed-buyer.md), let $I = J = 2$ with payoffs $u_{11} = u_1 > 0$, $u_{22} = u_2 > 0$ and $u_{12} = u_{21} = 0$, identify a type with $\theta = \Pr(\omega = \omega_1) \in [0, 1]$, and let $\theta^\ast = u_2/(u_1 + u_2)$ be the type indifferent between the actions. A binary experiment is given by $\pi_1 = \pi_{11}$ and $\pi_2 = \pi_{22}$ with $\pi_1 + \pi_2 \ge 1$, and its value is

$$
V(E, \theta) = \max\{\theta\pi_1u_1 + (1 - \theta)\pi_2u_2 - \max\{\theta u_1, (1 - \theta)u_2\},\ 0\},
$$

since following the signals gives the first term and reversing them gives

$$
\theta u_1(1 - \pi_1) + (1 - \theta)u_2(1 - \pi_2) \le (2 - \pi_1 - \pi_2)\max\{\theta u_1, (1 - \theta)u_2\} \le \max\{\theta u_1, (1 - \theta)u_2\}.
$$

*Two types.* The type is $\theta^H$ with probability $\gamma \in (0, 1)$ and $\theta^L$ otherwise, where $V(\bar E, \theta^H) > V(\bar E, \theta^L)$ and $\theta^H > \theta^\ast$. The types are *congruent* if $\theta^\ast < \theta^H < \theta^L$ and *noncongruent* if $\theta^L < \theta^\ast < \theta^H$. In a menu with a choice rule, type $\theta^L$ receives *no information* if it buys nothing or an experiment of value $0$ to it, *complete information* if it buys $\bar E$, and *partial information* otherwise.

*A continuum of types.* The type has a distribution $F$ on $[0, 1]$ with a density $f$. A binary experiment is *concentrated* if $\pi_1 = 1$ or $\pi_2 = 1$; it is then determined by $q = \pi_1u_1 - \pi_2u_2 \in [-u_2, u_1]$, the values $q = -u_2$ and $q = u_1$ being uninformative and $q = u_1 - u_2$ being $\bar E$, and its value is

$$
V(q, \theta) = \max\{\theta q + u_2 + \min\{u_1 - u_2 - q, 0\} - \max\{\theta u_1, (1 - \theta)u_2\},\ 0\}.
$$

A menu of concentrated experiments is described by a measurable $q : [0, 1] \to [-u_2, u_1]$, the experiment of each type.

## Depends on

- [Selling experiments to a privately informed buyer](selling-experiments-to-a-privately-informed-buyer.md)

## Proof depends on

None: the value formula is checked above, and the rest are definitions.

## Sources

- D. Bergemann, A. Bonatti and A. Smolin, "The design and price of information", *American Economic Review* 108(1) (2018), 1–49, <https://doi.org/10.1257/aer.20161079>: Section III, the binary environment, the indifferent type (13), binary experiments (14) and their value (15), the two-type setting of Section III.B with (16) and congruence, and the continuum of Section III.C with the parametrization by $q$ and (21). The normalization $u_{12} = u_{21} = 0$ is the one the source adopts without loss of generality.
