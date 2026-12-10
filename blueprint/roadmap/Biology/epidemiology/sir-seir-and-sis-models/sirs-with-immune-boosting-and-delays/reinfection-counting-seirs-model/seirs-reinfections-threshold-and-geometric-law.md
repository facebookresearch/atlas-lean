# SEIRS reinfections: threshold and geometric law

This page concerns the long-time behaviour of the SEIRS model whose compartments are split by the number of infections an individual has had. It asks how the population fractions in each infection class behave as time grows, on each side of the threshold given by the basic reproduction number.

Consider the SEIRS model with birth rate $b > 0$ (the source allows $b \ge 0$, but its endemic formulas divide by $b$ and the statements below fail at $b = 0$), natural death rate $\mu \ge 0$, contact rate $\beta > 0$, latency exit rate $\sigma > 0$, recovery rate $\gamma > 0$, waning rate $\omega > 0$ and disease-induced death rate $\nu \ge 0$. Split every compartment by the number of infections an individual has had: for $i \ge 1$, $S_i$ are susceptibles who have recovered $i-1$ times, $E_i$ and $I_i$ are exposed and infectious individuals in their $i$-th infection, and $R_i$ are those immune after their $i$-th recovery. The reinfection-counting system is

$$ \dot S_i = \omega R_{i-1} - \beta S_i \tfrac{I}{N} - \mu S_i, \quad \dot E_i = \beta S_i \tfrac{I}{N} - (\sigma+\mu) E_i, \quad \dot I_i = \sigma E_i - (\gamma+\mu+\nu) I_i, \quad \dot R_i = \gamma I_i - (\omega+\mu) R_i, $$

with $I = \sum_i I_i$, $N = \sum_i (S_i + E_i + I_i + R_i)$ and the convention $\omega R_0 = bN$ (newborns enter $S_1$). Throughout, $(S_i, E_i, I_i, R_i)_{i \ge 1}$ is the solution for a nonnegative initial condition in $(\ell^1)^4$ (quadruples of summable sequences) with $\sum_i (E_i(0) + I_i(0)) > 0$.

Let $\bar S_i = S_i / N$, $\bar E_i = E_i / N$, $\bar I_i = I_i / N$, $\bar R_i = R_i / N$ be the fractions, and $\bar S = S/N$, $\bar E = E/N$, $\bar I = I/N$, $\bar R = R/N$ the aggregated fractions, where $S = \sum_i S_i$, $E = \sum_i E_i$ and $R = \sum_i R_i$. The aggregated fractions solve the aggregated normalized system

$$ \dot{\bar S} = b - (\beta-\nu)\bar S \bar I + \omega \bar R - b \bar S, \quad \dot{\bar E} = \beta \bar S \bar I - (\sigma+b)\bar E + \nu \bar I \bar E, \quad \dot{\bar I} = \sigma \bar E - (\gamma+b+\nu)\bar I + \nu \bar I^2, \quad \dot{\bar R} = \gamma \bar I - (\omega+b)\bar R + \nu \bar I \bar R. $$

Let

$$ \mathcal R_0 = \frac{\sigma}{\sigma+b} \cdot \frac{\beta}{\gamma+\nu+b}. $$

**Theorem.** If $\mathcal R_0 < 1$, every fraction tends to $0$ except $\bar S_1 \to 1$. If $\mathcal R_0 > 1$, the aggregated normalized system has a unique positive equilibrium $(\bar S^*, \bar E^*, \bar I^*, \bar R^*)$, and with $\phi = \frac{\omega}{(\beta-\nu)\bar I^* + b} \cdot \frac{\gamma}{\omega + b - \nu \bar I^*} \cdot \frac{\bar I^*}{\bar S^*} \in (0,1)$, every indexed fraction converges geometrically in the index: $(\bar S_i, \bar E_i, \bar I_i, \bar R_i) \to \phi^{i-1} (\bar S_1^*, \bar E_1^*, \bar I_1^*, \bar R_1^*)$ for each $i \ge 1$, with $\bar S_1^* = b / ((\beta-\nu)\bar I^* + b)$, $\bar I_1^* = \bar S_1^* \bar I^* / \bar S^*$, $\bar E_1^* = \beta \bar I^* \bar S_1^* / (\sigma + b - \nu \bar I^*)$ and $\bar R_1^* = \gamma \bar I_1^* / (\omega + b - \nu \bar I^*)$.

## Expansion

Normalizing by $N$ removes $\mu$. At the endemic equilibrium the indexed equations are linear with the known force of infection $\beta \bar I^*$, so they form a first-order recursion in $i$: each recovered class $\bar R_{i-1}$ feeds $\bar S_i$ with the same gain at every step, and that gain is $\phi$.

## Sources

- M. Fang and P.-A. Bliman, *Modelling, Analysis, Observability and Identifiability of Epidemic Dynamics with Reinfections*, arXiv:2201.10157 (2022), Theorem 2 (Section IV). <https://doi.org/10.48550/arXiv.2201.10157> Published version: 2022 European Control Conference (ECC) (2022) 278–283, <https://doi.org/10.23919/ecc55457.2022.9838334>.
