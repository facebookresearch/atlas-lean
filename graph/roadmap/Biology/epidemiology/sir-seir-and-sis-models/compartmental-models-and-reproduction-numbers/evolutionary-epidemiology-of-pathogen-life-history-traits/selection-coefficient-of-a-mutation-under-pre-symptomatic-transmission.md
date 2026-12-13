# Selection coefficient of a mutation under pre-symptomatic transmission

Consider an epidemic model with susceptible fraction $S \in [0,1]$, asymptomatic class $A$ and pre-symptomatic class $P$. A fraction $f \in [0,1]$ of new infections become asymptomatic, the rest pre-symptomatic; pre-symptomatic individuals transmit at rate $\beta_P$ and develop symptoms at rate $\kappa_P$.

Let a mutant differ from the wild type by real trait differences $\Delta\beta_P$, $\Delta f$ and $\Delta\kappa_P$, and let $q_P$ be the mutant fraction among pre-symptomatic infections. Assume $\beta_P,\beta_P+\Delta\beta_P\ge0$, $\kappa_P,\kappa_P+\Delta\kappa_P>0$, and $f+\Delta f\in[0,1]$. Write $P_w$ and $P_m$ for the real-valued wild-type and mutant pre-symptomatic densities, so $q_P=P_m/(P_w+P_m)$. At a fixed observation time $t$, assume both densities are positive and satisfy the reduced class balances
$P_w'=[S(1-f)\beta_P-\kappa_P]P_w$ and
$P_m'=[S(1-f-\Delta f)(\beta_P+\Delta\beta_P)-(\kappa_P+\Delta\kappa_P)]P_m$.
The susceptible fraction and traits in these balances are their values at that time.

Then, to first order in the trait differences,

$$\frac{dq_P}{dt} = s\, q_P (1 - q_P), \tag{1a}$$

$$s = S(1 - f)\,\Delta\beta_P - S\beta_P\,\Delta f - \Delta\kappa_P. \tag{1b}$$

Here the first-order convention is the Taylor expansion at $\varepsilon=0$ when all trait differences are scaled by a common real parameter $\varepsilon$, with the current frequency held fixed. Extend the algebraic growth formula to every real $\varepsilon$ and write
$\sigma(\varepsilon)=S(1-f-\varepsilon\Delta f)(\beta_P+\varepsilon\Delta\beta_P)-(\kappa_P+\varepsilon\Delta\kappa_P)-[S(1-f)\beta_P-\kappa_P]$.
Then $\sigma(\varepsilon)=\varepsilon s-\varepsilon^2S\Delta f\Delta\beta_P$, $\sigma'(0)=s$, and the derivative at zero of $\sigma(\varepsilon)q_P(1-q_P)$ is $s q_P(1-q_P)$. The exact reduced frequency derivative at the observation time is $(s-S\Delta f\Delta\beta_P)q_P(1-q_P)$.

Since $0<q_P<1$, the genetic variation $q_P(1-q_P)$ is positive, and the first-order frequency velocity is positive exactly when $s>0$. Greater pre-symptomatic transmission, fewer asymptomatic infections, and a smaller progression rate contribute nonnegatively in their favorable directions: their respective contributions are nonnegative when $\Delta\beta_P\ge0$, $\Delta f\le0$, and $\Delta\kappa_P\le0$. With mean pre-symptomatic duration interpreted as the reciprocal of the positive constant progression rate, $1/(\kappa_P+\Delta\kappa_P)>1/\kappa_P$ exactly when $\Delta\kappa_P<0$.

## Expansion

Statement prerequisites:

- [Negative-binomial extinction probability is the least fixed point](../../../stochastic-epidemic-models/superspreading-and-negative-binomial-offspring/is-least-extinction-prob-nb-offspring.md)

## Sources

- T. Day, S. Gandon, S. Lion, S. P. Otto, "On the evolutionary epidemiology of SARS-CoV-2", Current Biology (2020), model of Figure 2, section "Modeling evolution", Eqs. (1a) and (1b), <https://doi.org/10.1016/j.cub.2020.06.031> (PMC7287426).
