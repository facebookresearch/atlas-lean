# Vaccination lowers the epidemic peak in one age class

This page concerns the SIRD epidemic model with vaccination and a single age class. It asks whether vaccinating from the start of a growing epidemic always lowers its peak number of infected individuals.

**Model.** With $n$ age classes, the susceptible, infected, recovered and deceased counts satisfy, for $k = 1,\dots,n$,

$$\dot S_k = -\lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - p_k\theta_k S_k, \qquad \dot I_k = \lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - (\gamma_{R_k} + \gamma_{D_k})I_k,$$

$$\dot R_k = \gamma_{R_k}I_k + p_k\theta_k S_k, \qquad \dot D_k = \gamma_{D_k}I_k,$$

where $M_{kj} \in [0, N_j]$ is the contact rate between classes, $\lambda$ the transmission probability, $\gamma_{R_k}, \gamma_{D_k} \in [0, 1]$ recovery and death rates, $N_k$ the (constant) class size, and $\theta_k(t)$ a vaccination rate with efficacy $p_k$. A dot denotes the derivative in time $t \ge 0$. The box of admissible states is $B = \{0 \le S_k \le N_k,\ 0 \le I_k \le N_k,\ 0 \le R_k \le N_k,\ 0 \le D_k \le N_k,\ k = 1,\dots,n\} \subset \mathbb{R}^{4n}$.

**Theorem.** Let $n = 1$ and drop the class index, so that $N$, $M$, $p$, $\gamma_R$ and $\gamma_D$ are the parameters of the single class. Consider two solutions $x(t)$ and $\bar x(t)$ of the model with the same initial condition $x(0) = \bar x(0) \in B$ such that

$$I(0) = \bar I(0) \ge 1, \qquad S(0) = \bar S(0) > \frac{N(\gamma_R + \gamma_D)}{\lambda M}.$$

The first is obtained without vaccination, $\theta(t) = 0$ for all $t \ge 0$. The second is obtained with an input $\theta$ for which there is $\delta > 0$ with $\theta(t) > 0$ for all $t \in [0, \delta]$ and $\theta(t) \ge 0$ for all $t > \delta$. Then

$$\max_{t \ge 0} \bar I(t) < \max_{t \ge 0} I(t).$$

## Depends on

No page: the statement is self-contained.

## Sources

- Candy Sonveaux, Christophe Prieur, Gildas Besançon and Joseph J. Winkin, "Observer-based output feedback for an age-structured SIRD model", arXiv:2410.19481 (2024), Section IV, Proposition 3 (the input lowers the peak of infected individuals), <https://doi.org/10.48550/arXiv.2410.19481>. Published version: IEEE Transactions on Automatic Control 71 (2026) 583–589, <https://doi.org/10.1109/tac.2025.3600590>.
