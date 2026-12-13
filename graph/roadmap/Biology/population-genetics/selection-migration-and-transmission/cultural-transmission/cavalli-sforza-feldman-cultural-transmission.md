# Cavalli-Sforza & Feldman cultural transmission threshold theorem

This node covers L. L. Cavalli-Sforza and M. W. Feldman's threshold results (1981) for a dichotomous cultural trait $H$ (alternative $h$) under vertical and oblique transmission and viability selection. Let $u \in [0, 1]$ be the frequency of $H$ among adults. Parents pair at random, and the child of an $H \times H$, $H \times h$, $h \times H$ or $h \times h$ pair (mother first) acquires $H$ vertically with probability $b_3$, $b_2$, $b_1$ or $b_0 \in [0, 1]$. Vertical transmission under random mating gives the quadratic recurrence (Cavalli-Sforza and Feldman 1981, §2.2)

$$
u' = T(u) = b_3 u^2 + (b_1 + b_2)\, u (1 - u) + b_0 (1 - u)^2 .
$$

Adding oblique transmission (with probability $f \in [0, 1]$ the child instead copies a random adult of the parental generation) and viability selection (carriers of $H$ survive with relative viability $1 - s$, $s < 1$) gives (§2.6 and §3.2)

$$
g(u) = (1 - f)\, T(u) + f u, \qquad u' = F(u) = \frac{(1 - s)\, g(u)}{1 - s\, g(u)} .
$$

Take faithful transmission between like parents, $b_3 = 1$ and $b_0 = 0$, so that $F$ maps $[0, 1]$ into itself and fixes $0$ and $1$. Without oblique transmission and selection ($f = s = 0$) the recurrence is $u' - u = (b_1 + b_2 - 1)\, u (1 - u)$, so $H$ goes to fixation from every $u \in (0, 1)$ when $b_1 + b_2 > 1$ and is lost when $b_1 + b_2 < 1$. In general, let

$$
\rho_0 = (1 - s)\bigl((1 - f)(b_1 + b_2) + f\bigr), \qquad \rho_1 = \frac{(1 - f)\bigl(2 - (b_1 + b_2)\bigr) + f}{1 - s}
$$

be the multipliers $F'(0)$ and $F'(1)$, the invasion rates of $H$ into a population of $h$ and of $h$ into a population of $H$. Then:

1. (No protected polymorphism) $\rho_0 \rho_1 \le 1$, since the two bracketed factors sum to $2$; so $\rho_0$ and $\rho_1$ are never both greater than $1$.
2. (Invasion and fixation of $H$) If $\rho_0 > 1$, every orbit started in $(0, 1]$ converges to $1$. With $s > 0$ this is the invasion and fixation of a deleterious trait by cultural transmission, under the condition $(1 - s)\bigl((1 - f)(b_1 + b_2) + f\bigr) > 1$.
3. (Loss of $H$) If $\rho_1 > 1$, every orbit started in $[0, 1)$ converges to $0$.
4. (Bistability) If $\rho_0 < 1$ and $\rho_1 < 1$, then $u^* = (\rho_0 - 1)/\bigl((\rho_0 - 1) + (1 - s)(\rho_1 - 1)\bigr) \in (0, 1)$ is a fixed point, orbits started in $[0, u^*)$ converge to $0$, and orbits started in $(u^*, 1]$ converge to $1$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Derivation of the vertical-transmission recurrence $T$ under random mating from the parental transmission probabilities $(b_0, b_1, b_2, b_3)$.
2. Coupling with oblique transmission $f$ and viability selection $1 - s$, giving the rational map $F$ on $[0, 1]$, and its fixed points $0$, $1$ and $u^*$ when $b_3 = 1$, $b_0 = 0$.
3. Global convergence on $[0, 1]$ in the three regimes $\rho_0 > 1$, $\rho_1 > 1$ and $\rho_0, \rho_1 < 1$, and the impossibility of $\rho_0, \rho_1 > 1$.

## Sources

- L. L. Cavalli-Sforza and M. W. Feldman, *Cultural Transmission and Evolution: A Quantitative Approach*, Monographs in Population Biology, Vol. 16, Princeton University Press, Princeton, 1981: §2.2 "Vertical transmission", §2.6 "Natural selection", §3.1 "Oblique transmission" and §3.2 "Oblique and vertical transmission with natural selection".
