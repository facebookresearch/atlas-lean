# Pulse vaccination model for connected regions

$N\ge1$ connected regions (patches) each have susceptible $S_i$, infectious $I_i$, recovered $R_i$ and an environmental pathogen reservoir $G_i$. There are constant births $b_i>0$, a fraction $p_i\in[0,1]$ of which is vaccinated at birth, deaths $\mu_i>0$, recovery $\gamma_i\ge0$, direct and environmental transmission rates $\beta_{ij}(t),\epsilon_{ij}(t)\ge0$, shedding $\xi_i(t)\ge0$ and decay $\nu_i(t)>0$ of the reservoir, all four continuous and $\tau$-periodic in $t$, and movement matrices $(m_{ij}),(k_{ij}),(l_{ij})$ for the three classes, with nonnegative entries off the diagonal and column sums $0$, so that movement does not change the total numbers:

$$
\dot S_i=(1-p_i)b_i-\mu_iS_i-S_i\sum_j\beta_{ij}(t)I_j-S_i\sum_j\epsilon_{ij}(t)G_j+\sum_jm_{ij}S_j,
$$

$$
\dot I_i=S_i\sum_j\beta_{ij}(t)I_j+S_i\sum_j\epsilon_{ij}(t)G_j-(\mu_i+\gamma_i)I_i+\sum_jk_{ij}I_j,\qquad \dot G_i=\xi_i(t)I_i-\nu_i(t)G_i,
$$

with $\dot R_i=p_ib_i+\gamma_iI_i-\mu_iR_i+\sum_jl_{ij}R_j$. In region $i$ a pulse vaccination at times $t_{i,n}$, on a $\tau$-periodic schedule of its own with finitely many pulses in a period, moves the fraction $\psi_{i,n}\in[0,1]$ of the susceptibles to $R_i$: $S_i(t_{i,n}^+)=(1-\psi_{i,n})S_i(t_{i,n}^-)$. At a pulse time the value of a solution is its left limit, the value before the pulse.

**Reproduction number.** Let $\overline S(t)$ be the [disease-free $\tau$-periodic solution](disease-free-periodic-solution-with-regional-pulses.md). The linearization of the infected classes $(I,G)$ along it is $\dot y=(F(t)-V(t))y$ with the blocks

$$
F=\begin{pmatrix}(\overline S_i\beta_{ij})&(\overline S_i\epsilon_{ij})\\0&0\end{pmatrix},\qquad
V=\begin{pmatrix}\operatorname{diag}(\mu_i+\gamma_i)-(k_{ij})&0\\-\operatorname{diag}(\xi_i)&\operatorname{diag}(\nu_i)\end{pmatrix} .
$$

Here $F$ contains the new infections of people, and shedding belongs to $V$. The number $R_e$ is the spectral radius of the [next-generation operator](../../../reproduction-numbers/basic-reproduction-number-in-periodic-environments/next-generation-operator-in-a-periodic-environment.md) of $F$ and $V$. That page asks for continuous $F$; here $F$ is $\tau$-periodic with finitely many jumps in a period, at the pulses, and the same formula still defines a bounded operator from the continuous $\tau$-periodic functions to themselves.

## Depends on

- [The disease-free periodic solution with regional pulse vaccination](disease-free-periodic-solution-with-regional-pulses.md)
- [Next-generation operator and reproduction number in a periodic environment](../../../reproduction-numbers/basic-reproduction-number-in-periodic-environments/next-generation-operator-in-a-periodic-environment.md)

## Proof depends on

- [Metzler matrices generate nonnegative semigroups](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-nonneg-of-off-diag-nonne.md), for the class $I$ without new infections
- [Variation of constants for time-varying linear systems](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md), for the class $G$ driven by $I$, in the proof that the operator is well defined

## Expansion

Compare the assumptions on the movement matrices, the class $R_i$ and the splitting into $F$ and $V$ with Sections 2 and 4 of the cited article.

## Sources

- Cameron Browne, Robert Smith?, Lydia Bourouiba, "From regional pulse vaccination to global disease eradication: insights from a mathematical model of Poliomyelitis", Journal of Mathematical Biology 71(1) (2015), 215–253, <https://doi.org/10.1007/s00285-014-0810-y>; arXiv version (2013), <https://doi.org/10.48550/arXiv.1309.0265>, to which the locators refer: Section 2 for the model, and Section 4 for the reproduction number.
