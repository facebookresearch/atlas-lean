# Technique choice under uncertainty and equilibrium

There are $n$ sectors, each with a representative competitive firm producing a differentiated good. The firm in sector $i$ chooses one technique $\alpha_i = (\alpha_{i1}, \dots, \alpha_{in})$ from

$$\mathcal A_i = \{\alpha_i \in [0, 1]^n : \sum_j \alpha_{ij} \le \bar\alpha_i\},$$

where $0 < 1 - \bar\alpha_i < 1$ bounds the labor share below. Under technique $\alpha_i$ it produces

$$F(\alpha_i, L_i, X_i) = e^{\varepsilon_i} A_i(\alpha_i)\, \zeta(\alpha_i)\, L_i^{1 - \sum_j \alpha_{ij}} \prod_{j=1}^n X_{ij}^{\alpha_{ij}},$$

where

$$\zeta(\alpha_i)^{-1} = \bigl(1 - \sum_j \alpha_{ij}\bigr)^{1 - \sum_j \alpha_{ij}} \prod_j \alpha_{ij}^{\alpha_{ij}}$$

and $A_i$ is smooth and strictly log-concave, that is, $\log A_i$ is strictly concave (Assumption 1). The productivity shocks are jointly normal, $\varepsilon \sim \mathcal N(\mu, \Sigma)$ with $\Sigma$ positive definite. A risk-averse representative household supplies one unit of labor inelastically and maximizes $u\bigl(\prod_i (C_i/\beta_i)^{\beta_i}\bigr)$, with $u$ CRRA with coefficient of relative risk aversion $\rho \ge 1$, that is, $u(Y) = Y^{1-\rho}/(1-\rho)$ if $\rho > 1$ and $u(Y) = \log Y$ if $\rho = 1$, $\beta_i > 0$ and $\sum_i \beta_i = 1$, subject to $\sum_i P_i C_i \le 1$ in every state; the wage is the numeraire, $Y = \prod_i (C_i/\beta_i)^{\beta_i}$ is GDP, $P = \prod_i P_i^{\beta_i}$ and the stochastic discount factor is $\Lambda = u'(Y)/P$.

Techniques are chosen before $\varepsilon$ is realized, and quantities after. The unit cost under technique $\alpha_i$ is

$$K_i(\alpha_i, P) = \min\{L_i + \sum_j P_j X_{ij} : F(\alpha_i, L_i, X_i) \ge 1\}.$$

An *equilibrium* is a technique choice $\alpha^* = (\alpha^*_1, \dots, \alpha^*_n)$ and a stochastic tuple $(P^*, C^*, L^*, X^*, Q^*)$ such that:

1. each $\alpha^*_i$ maximizes $\mathbb E\bigl[\Lambda^* Q^*_i (P^*_i - K_i(\alpha_i, P^*))\bigr]$ over $\alpha_i \in \mathcal A_i$, given $P^*$, $Q^*_i$ and $\Lambda^* = u'(Y^*)/P^*$;
2. the factor demands per unit of output $L^*_i/Q^*_i$ and $X^*_i/Q^*_i$ solve the unit-cost problem under $\alpha^*_i$ at prices $P^*$;
3. $C^*$ maximizes the household's utility subject to its budget constraint at prices $P^*$;
4. prices equal unit costs: $P^*_i = K_i(\alpha^*_i, P^*)$;
5. markets clear: $C^*_i + \sum_j X^*_{ji} = Q^*_i = F(\alpha^*_i, L^*_i, X^*_i)$ for every $i$, and $\sum_i L^*_i = 1$.

Conditions 2–5 are the competitive equilibrium conditions of an economy with the network $\alpha^*$ fixed; Section 2 of the source derives closed forms for unit costs and GDP, which this page does not state.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Kopytov, B. Mishra, K. Nimark and M. Taschereau-Dumouchel, "Endogenous production networks under supply chain uncertainty", *Econometrica* 92(5):1621–1659, 2024, <https://doi.org/10.3982/ECTA20629>: Section 2 (techniques and the production function (1), Assumption 1, normal shocks, household preferences (3)–(6), unit costs (7)–(8), technique choice (9), unit-cost pricing (10) and Definition 1).
