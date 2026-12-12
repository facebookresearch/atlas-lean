# Partial likelihood of onset order under a gravity-type invasion hazard

Let $N$ locations have epidemic onset times $t_1, \dots, t_N$ (assumed distinct), population sizes
$N_j > 0$ and pairwise connection weights $d_{ij} > 0$ (geographic distance, or a mobility flow
such as commuters or air passengers). For each location $j$ let $\mathcal I_{t_j}$ be the set of
locations already infected before $t_j$. Model the conditional intensity of onset in $j$ as

$$\lambda(t_j \mid \mathcal H_{t_j}) = \lambda_0(t_j)\left[ N_j^{\mu}\,
\frac{\sum_{i \in \mathcal I_{t_j}} d_{ij}^{\gamma}}{\big(\sum_{k \ne j} d_{jk}^{\gamma}\big)^{\varepsilon}}
+ \rho \right],$$

with an arbitrary positive baseline hazard $\lambda_0$, population exponent $\mu$, connectivity
exponent $\gamma$ (replaced by $-\gamma$ when $d$ is a distance, so that $\gamma > 0$ means risk
decays with distance), normalization exponent $\varepsilon \in [0,1]$ and external seeding rate
$\rho \ge 0$. For a location $k$ in the risk-set at time $t_j$, the set $\{k : t_k \ge t_j\}$ of locations not yet infected, let $\lambda_k(t_j \mid \mathcal H_{t_j})$ be its intensity at time $t_j$ given the same history: the bracket above for $k$, with the baseline $\lambda_0(t_j)$,

$$\lambda_k(t_j \mid \mathcal H_{t_j}) = \lambda_0(t_j)\left[ N_k^{\mu}\,
\frac{\sum_{i \in \mathcal I_{t_j}} d_{ik}^{\gamma}}{\big(\sum_{l \ne k} d_{kl}^{\gamma}\big)^{\varepsilon}}
+ \rho \right],$$

so that $\lambda_j(t_j \mid \mathcal H_{t_j}) = \lambda(t_j \mid \mathcal H_{t_j})$. The probability that $j$ is infected at time $t_j$, as opposed to all other locations in the risk-set at time $t_j$, is

$$P_j = \frac{\lambda(t_j \mid \mathcal H_{t_j})}{\sum_{k:\, t_k \ge t_j} \lambda_k(t_j \mid \mathcal H_{t_j})},$$

and $(\mu, \gamma, \varepsilon, \rho)$ are estimated by maximizing the partial
log-likelihood

$$L_p = \sum_{j=1}^{N} \log P_j ,$$

which does not depend on $\lambda_0$: the baseline hazard need not be estimated.

## Remarks

The source prints the partial likelihood as "$P_j=\frac{\lambda(t_j\mid H_{t_j})}{\sum_{k:t_k\ge t_j}\lambda(t_k\mid H_{t_k})}$", introduced by "Adopting the notation of Diggle [22], the partial likelihood for city $j$ is given by". Read literally, its denominator takes each location $k$ of the risk-set at its own onset time $t_k$, with the history $H_{t_k}$, and so with the baseline $\lambda_0(t_k)$; read so, the baseline does not drop out of $P_j$ (see the Expansion). The statement follows the source's account of that denominator: "Notice that the sum in the denominator is over the risk-set at time $t_j$, the set of susceptible populations at time $t_j$. Therefore $P_j$ is the probability that city $j$ is infected at time $t_j$, as opposed to all other cities in the risk-set at time $t_j$." Of the baseline the source says: "the time-varying baseline hazard, $\lambda_0(t_j)$, need not be estimated to obtain estimates of parameters of interest – $\mu$, $\gamma$, $\varepsilon$, $\rho$" (Materials and Methods, "Semi-parametric mechanistic model of the infectious process").

## Expansion

This is Cox's partial likelihood applied to a spatio-temporal point process: conditioning on the
observed onset times leaves only the information in their order, so the time-varying baseline
(seasonal forcing, climate, reporting) is an infinite-dimensional nuisance parameter that need not
be modelled. The bracket is a gravity-type force of infection. $\mu > 0$ means larger cities are
invaded preferentially (hierarchical spread). $\varepsilon = 0$ gives density-dependent pressure,
summing contributions of all infected neighbours, while $\varepsilon = 1$ gives
density-independent pressure, the weighted fraction of a city's neighbours that are infected.
Different choices of $d_{ij}$ are compared by the Akaike information criterion of the maximized
partial likelihood; in the source, work-commute flows explain US influenza onset order better than
air traffic or geographic distance.

Derived here, not stated in the source: every term of $P_j$ above carries the factor $\lambda_0(t_j)$, so $P_j = w_j(t_j)\big/\sum_{k:\, t_k \ge t_j} w_k(t_j)$, where $w_k(t_j)$ is the bracket of $\lambda_k(t_j \mid \mathcal H_{t_j})$, and neither $P_j$ nor $L_p$ depends on $\lambda_0$. A denominator that gives a location $k$ of the risk-set the factor $\lambda_0(t_k)$ instead, as the printed formula read literally does, makes $P_j$ depend on $\lambda_0$: with two locations at risk at $t_j$, $j$ and $k$ with $t_k \gt t_j$, $w_j$ the bracket of $\lambda(t_j \mid \mathcal H_{t_j})$ and $w_k$ the bracket of $\lambda(t_k\mid H_{t_k})$, it gives $P_j = \lambda_0(t_j)w_j/\big(\lambda_0(t_j)w_j + \lambda_0(t_k)w_k\big)$, which for $\lambda_0(t_j) = 1$, $\lambda_0(t_k) = 2$ and $w_j = w_k$ is $1/3$, against $1/2$ for a constant baseline.

## Sources

- V. Charu, S. Zeger, J. Gog, O. N. Bjørnstad, S. Kissler, L. Simonsen, B. T. Grenfell, C. Viboud,
  "Human mobility and the spatial transmission of influenza in the United States", PLoS
  Computational Biology 13 (2017) e1005382, Materials and Methods, "Semi-parametric mechanistic
  model of the infectious process", <https://doi.org/10.1371/journal.pcbi.1005382> (PMC5349690).
