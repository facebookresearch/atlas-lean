# Multisector growth model with a carbon externality

In the model of Golosov, Hassler, Krusell and Tsyvinski, time is discrete, $t = 0, 1, \dots$, and a representative household maximizes $\mathbb{E}_0 \sum_{t \ge 0} \beta^t U(C_t)$ with $\beta \in (0,1)$. Final output is $Y_t = F_{0t}(K_{0t}, N_{0t}, E_{0t}, S_t)$, where $E_{0t} = (E_{01t}, \dots, E_{0It})$ are energy inputs and $S_t$ is the stock of carbon in the atmosphere; it satisfies $C_t + K_{t+1} = Y_t + (1 - \delta) K_t$, with capital depreciation rate $\delta$. Energy of type $i$ is produced by $E_{it} = F_{it}(K_{it}, N_{it}, E_{it}^{\text{in}}, R_{it}) \ge 0$, where $R_{it}$ is the remaining stock of an exhaustible source, $R_{i,t+1} = R_{it} - E_{it} \ge 0$; capital, labour and each energy type are allocated across sectors, $\sum_i K_{it} = K_t$, $\sum_i N_{it} = N_t$ and $E_{jt} = \sum_i E_{ijt}$. Sectors $1, \dots, I_g - 1$ are *dirty*: one unit of their energy emits one unit of carbon, with fossil emissions $E^f_t = \sum_{i < I_g} E_{it}$; the remaining sectors are clean. The *marginal externality damage* of emissions at $t$, in units of the time-$t$ final good, is

$$
\Lambda^s_t = -\,\mathbb{E}_t \sum_{j \ge 0} \beta^j \frac{U'(C_{t+j})}{U'(C_t)} \frac{\partial F_{0,t+j}}{\partial S_{t+j}} \frac{\partial S_{t+j}}{\partial E_{it}}, \qquad i < I_g,
$$

evaluated along a solution of the planner's problem and counted positive when carbon lowers output. It is the same for all dirty sources, because one unit of each dirty energy emits one unit of carbon, so $\partial S_{t+j}/\partial E_{it}$ does not depend on $i < I_g$.

The specialized assumptions are:

1. logarithmic utility, $U(C) = \log C$;
2. exponential damages,

    $$
    F_{0t}(K, N, E, S) = e^{-\gamma_t (S - \bar S)} \tilde F_{0t}(K, N, E),
    $$

    with $\bar S$ the pre-industrial carbon stock and $\gamma_t$ possibly time- and state-dependent;

3. a linear carbon cycle, $S_t - \bar S = \sum_{s=0}^{t+T} (1 - d_s) E^f_{t-s}$ with $d_s \in [0, 1]$, emissions counted from industrialization at date $-T$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Golosov, J. Hassler, P. Krusell and A. Tsyvinski, "Optimal taxes on fossil fuel in general equilibrium", *Econometrica* 82(1):41–88, 2014, <https://doi.org/10.3982/ECTA10217>; this page follows the working paper (NBER Working Paper 17348, August 2011): Section 2.1 (equations (1)–(4)), Section 2.2 (Assumptions 1–3, equation (5)), Section 2.3 (equations (7)–(9)). Its correspondence with the published article has not been assessed.
