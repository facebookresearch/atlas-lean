# Mean reinfection counts at the SEIRS equilibrium

This page concerns the endemic equilibrium of the SEIRS model whose compartments are split by the number of infections an individual has had. It asks how many infections susceptible individuals have had on average, and in which infection exposed, infectious and recovered individuals are on average.

Consider the SEIRS model with birth rate $b > 0$ (the source allows $b \ge 0$, but its endemic formulas divide by $b$ and the statements below fail at $b = 0$), natural death rate $\mu \ge 0$, contact rate $\beta > 0$, latency exit rate $\sigma > 0$, recovery rate $\gamma > 0$, waning rate $\omega > 0$ and disease-induced death rate $\nu \ge 0$. Split every compartment by the number of infections an individual has had: for $i \ge 1$, $S_i$ are susceptibles who have recovered $i-1$ times, $E_i$ and $I_i$ are exposed and infectious individuals in their $i$-th infection, and $R_i$ are those immune after their $i$-th recovery. The reinfection-counting system is

$$ \dot S_i = \omega R_{i-1} - \beta S_i \tfrac{I}{N} - \mu S_i, \quad \dot E_i = \beta S_i \tfrac{I}{N} - (\sigma+\mu) E_i, \quad \dot I_i = \sigma E_i - (\gamma+\mu+\nu) I_i, \quad \dot R_i = \gamma I_i - (\omega+\mu) R_i, $$

with $I = \sum_i I_i$, $N = \sum_i (S_i + E_i + I_i + R_i)$ and the convention $\omega R_0 = bN$ (newborns enter $S_1$). Take the solution for a nonnegative initial condition in $(\ell^1)^4$ (quadruples of summable sequences) with $\sum_i (E_i(0) + I_i(0)) > 0$.

Let $\bar S_i = S_i / N$, $\bar E_i = E_i / N$, $\bar I_i = I_i / N$, $\bar R_i = R_i / N$ be the fractions, and $\bar S = S/N$, $\bar E = E/N$, $\bar I = I/N$, $\bar R = R/N$ the aggregated fractions, where $S = \sum_i S_i$, $E = \sum_i E_i$ and $R = \sum_i R_i$. The aggregated fractions solve the aggregated normalized system

$$ \dot{\bar S} = b - (\beta-\nu)\bar S \bar I + \omega \bar R - b \bar S, \quad \dot{\bar E} = \beta \bar S \bar I - (\sigma+b)\bar E + \nu \bar I \bar E, \quad \dot{\bar I} = \sigma \bar E - (\gamma+b+\nu)\bar I + \nu \bar I^2, \quad \dot{\bar R} = \gamma \bar I - (\omega+b)\bar R + \nu \bar I \bar R. $$

Let

$$ \mathcal R_0 = \frac{\sigma}{\sigma+b} \cdot \frac{\beta}{\gamma+\nu+b}. $$

If $\mathcal R_0 > 1$, let $(\bar S^*, \bar E^*, \bar I^*, \bar R^*)$ be the unique positive equilibrium of the aggregated normalized system, let

$$ \phi = \frac{\omega}{(\beta-\nu)\bar I^* + b} \cdot \frac{\gamma}{\omega + b - \nu \bar I^*} \cdot \frac{\bar I^*}{\bar S^*}, $$

and let $\bar S_i^*$, $\bar E_i^*$, $\bar I_i^*$, $\bar R_i^*$ be the limits of $\bar S_i$, $\bar E_i$, $\bar I_i$, $\bar R_i$ as $t \to \infty$, the endemic equilibrium of the indexed fractions. By [SEIRS reinfections: threshold and geometric law](seirs-reinfections-threshold-and-geometric-law.md), these limits exist, $0 < \phi < 1$, and $\bar S_i^* = \phi^{i-1} \bar S_1^*$, and likewise for $E$, $I$ and $R$.

A susceptible in $S_i$ has had $i-1$ past infections, and an exposed, infectious or recovered individual in $E_i$, $I_i$ or $R_i$ has infection rank $i$. At the endemic equilibrium, the mean number of past infections of a susceptible is $\sum_i (i-1)\bar S_i^* / \sum_i \bar S_i^*$, and the mean infection rank of an exposed, infectious or recovered individual is $\sum_i i \bar E_i^* / \sum_i \bar E_i^*$, $\sum_i i \bar I_i^* / \sum_i \bar I_i^*$ or $\sum_i i \bar R_i^* / \sum_i \bar R_i^*$ respectively.

**Theorem.** If $\mathcal R_0 > 1$, at the endemic equilibrium the number of past infections of a susceptible has mean $\phi/(1-\phi)$, and the infection rank of an exposed, infectious or recovered individual has mean $1/(1-\phi)$. Without disease mortality ($\nu = 0$), the mean rank $1/(1-\phi) = (\beta(\omega+b) - \gamma\omega)/(\beta(\omega+b) - \gamma\omega\mathcal R_0)$.

## Expansion

A geometric profile in $i$ means that the number of past infections is geometrically distributed, and the means follow from $\sum_i i \phi^{i-1} = (1-\phi)^{-2}$.

## Sources

- M. Fang and P.-A. Bliman, *Modelling, Analysis, Observability and Identifiability of Epidemic Dynamics with Reinfections*, arXiv:2201.10157 (2022), Theorem 4 and Corollary 2 (Section V). <https://doi.org/10.48550/arXiv.2201.10157> Published version: 2022 European Control Conference (ECC) (2022) 278–283, <https://doi.org/10.23919/ecc55457.2022.9838334>.
