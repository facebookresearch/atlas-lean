# Dissipativity of the Holt–Lawton model

This page concerns the stochastic Holt–Lawton model of $k$ host species that share one parasitoid, with random host fitnesses, random attack rates and random parasitoid immigration. It asks whether all solutions end up in one bounded region, although the hosts have no direct density dependence.

**Model.** Let $k \ge 1$ be the number of host species. Let $x_1, \dots, x_k \ge 0$ be host densities, $x = (x_1, \dots, x_k)$, and $y \ge 0$ the density of a shared parasitoid in generation $t$. A host of species $i$ escapes parasitism with probability $\exp(-a_i(t) y(t))$ (Poisson attacks), where $a_i(t)$ is the attack rate of the parasitoid on host $i$; escapers produce $R_i(t)$ offspring, every parasitized host yields one parasitoid, and $I(t)$ parasitoids immigrate:

$$x_i(t+1) = R_i(t)\, x_i(t)\, e^{-a_i(t) y(t)}, \qquad y(t+1) = \sum_{i=1}^k x_i(t)\big(1 - e^{-a_i(t) y(t)}\big) + I(t).$$

Assume (A1) for each $i$ the $R_i(t)$ are i.i.d. (independent and identically distributed) in $[\underline R, \bar R]$ with $\underline R > 0$; (A2) the $a_i(t)$ are i.i.d. in $[\underline a, \bar a]$ with $\underline a > 0$; (A3) the $I(t)$ are i.i.d. in $[\underline I, \bar I]$ with $\underline I > 0$. Here $\underline R, \bar R$, $\underline a, \bar a$ and $\underline I, \bar I$ are the lower and upper bounds of these ranges. A compact set is a closed and bounded set. The set $[0,\infty)^k \times [\underline I, \infty)$ is the set of states $(x, y)$ with all host densities nonnegative and parasitoid density at least $\underline I$. A nonnegative initial condition is a starting state with $x_i(0) \ge 0$ for all $i$ and $y(0) \ge 0$.

**Proposition.** There is a compact set $\mathcal{S} \subset [0,\infty)^k \times [\underline I, \infty)$ with $(x(t), y(t)) \in \mathcal{S}$ for all $t \ge 4$ and every nonnegative initial condition, despite the absence of direct host density dependence.

## Sources

- S. J. Schreiber, "The $P^*$ rule in the stochastic Holt–Lawton model of apparent competition", arXiv:2007.01953 (2020), Proposition 1 (Section 3), <https://doi.org/10.48550/arXiv.2007.01953>.
