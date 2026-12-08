# Well-posedness of the SEIRS reinfection system

This page concerns the SEIRS model in which every compartment is split by the number of infections an individual has had. It asks whether the resulting infinite system of differential equations has a well-defined solution, and how that solution relates to the classical SEIRS system.

Consider the SEIRS model with birth rate $b > 0$, natural death rate $\mu \ge 0$, contact rate $\beta > 0$, latency exit rate $\sigma > 0$, recovery rate $\gamma > 0$, waning rate $\omega > 0$ and disease-induced death rate $\nu \ge 0$. Split every compartment by the number of infections an individual has had: for $i \ge 1$, $S_i$ are susceptibles who have recovered $i-1$ times, $E_i$ and $I_i$ are exposed and infectious individuals in their $i$-th infection, and $R_i$ are those immune after their $i$-th recovery. The reinfection-counting system is

$$ \dot S_i = \omega R_{i-1} - \beta S_i \tfrac{I}{N} - \mu S_i, \quad \dot E_i = \beta S_i \tfrac{I}{N} - (\sigma+\mu) E_i, \quad \dot I_i = \sigma E_i - (\gamma+\mu+\nu) I_i, \quad \dot R_i = \gamma I_i - (\omega+\mu) R_i, $$

with $I = \sum_i I_i$, $N = \sum_i (S_i + E_i + I_i + R_i)$ and the convention $\omega R_0 = bN$ (newborns enter $S_1$). The totals are $S = \sum_i S_i$, $E = \sum_i E_i$, $I = \sum_i I_i$ and $R = \sum_i R_i$, and the classical SEIRS system for them, with $N = S + E + I + R$, is

$$ \dot S = bN - \beta S \tfrac{I}{N} + \omega R - \mu S, \quad \dot E = \beta S \tfrac{I}{N} - (\sigma+\mu) E, \quad \dot I = \sigma E - (\gamma+\mu+\nu) I, \quad \dot R = \gamma I - (\omega+\mu) R. $$

Here $(\ell^1)^4$ is the space of quadruples $(S_i, E_i, I_i, R_i)_{i \ge 1}$ of summable sequences, with norm the sum of the four $\ell^1$ norms. A solution on $[0, T)$ is a function of $t$ with values in the nonnegative elements of $(\ell^1)^4$, each of whose components is continuous, whose norm is bounded on $[0, T)$, and which satisfies the integral form of the reinfection-counting system. The solution is positive at $t$ when every $S_i(t)$, $E_i(t)$, $I_i(t)$, $R_i(t)$ is positive.

**Theorem.** For every nonnegative initial condition in $(\ell^1)^4$ with $\sum_i (E_i(0) + I_i(0)) > 0$ and every $T > 0$, there is a unique solution on $[0, T)$; it is positive for $t > 0$ and its totals solve the SEIRS system.

## Expansion

Existence follows by truncating the infinite system and passing to the limit, using that the totals obey the finite SEIRS system; uniqueness comes from a Grönwall estimate in $\ell^1$.

## Sources

- M. Fang and P.-A. Bliman, *Modelling, Analysis, Observability and Identifiability of Epidemic Dynamics with Reinfections*, arXiv:2201.10157 (2022), Theorem 1 (Section III). <https://doi.org/10.48550/arXiv.2201.10157> Published version: 2022 European Control Conference (ECC) (2022) 278–283, <https://doi.org/10.23919/ecc55457.2022.9838334>.
