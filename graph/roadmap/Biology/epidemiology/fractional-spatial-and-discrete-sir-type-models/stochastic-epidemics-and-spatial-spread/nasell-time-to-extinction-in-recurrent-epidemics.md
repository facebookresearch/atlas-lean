# Nåsell's time to extinction in recurrent epidemics

For the stochastic SIR model with births and deaths, the time to extinction from quasi-stationarity is exponentially distributed with mean equal to the reciprocal of the infective removal rate times the quasi-stationary probability of a single infective, which Nåsell approximates to obtain explicit extinction times and critical community sizes.

Let $(S_t,I_t)$ be the Markov SIR process with demography in a population of nominal size $N$: births at rate $\mu N$ into $S$, deaths at rate $\mu$ per individual, infection at rate $\beta SI/N$ and recovery at rate $\gamma I$, with $\mu,\beta,\gamma>0$ and $R_0=\beta/(\gamma+\mu)>1$. Let $q$ be the quasi-stationary distribution on states with $I\ge 1$ and $\tau_Q$ the extinction time started from $q$.

**Theorem (Nåsell, 1999).** Under the hypotheses above, $\tau_Q$ is exponentially distributed and

$$
\mathbb{E}\tau_Q=\frac{1}{(\gamma+\mu)\sum_{s}q_{(s,1)}} ,
$$

and, using a bivariate normal approximation of $q$ around the endemic point for large $N$ and small $\mu/\gamma$, the marginal probability $\sum_sq_{(s,1)}$ is explicitly approximated, giving extinction times that grow rapidly with $N$ and an explicit critical community size above which the infection persists over long periods.

## Depends on

None.

## Proof depends on

- [Extinction time of the stochastic logistic SIS epidemic](../../sir-seir-and-sis-models/sis-epidemic-model/extinction-time-of-the-stochastic-logistic-epidemic.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bivariate Markov SIR model with demography and its quasi-stationary distribution.
2. Exponential law of $\tau_Q$ and the identity for its mean.
3. Normal approximation of the quasi-stationary distribution and the critical community size.

## Sources

- [I. Nåsell, *On the Time to Extinction in Recurrent Epidemics*, Journal of the Royal Statistical Society Series B 61 (1999), 309-330](https://doi.org/10.1111/1467-9868.00178)
