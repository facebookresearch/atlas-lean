# Spectral-radius stationarity criterion and mean rates of linear Hawkes processes

A linear multivariate Hawkes process admits a unique stationary version with finite firing rates whenever the spectral radius of its nonnegative branching matrix is strictly less than one, with mean rates given by the Neumann resolvent.

**Theorem.** Let $(\mu, \Phi)$ define a $d$-variate linear Hawkes process with $\mu \in (0, \infty)^d$, nonnegative integrable kernels $\phi_{ij} \ge 0$, and branching matrix $G_{ij} = \int_0^\infty \phi_{ij}(u)\, du$. If the spectral radius satisfies

$$
\rho(G) < 1,
$$

then:

1. $I_d - G$ is invertible with convergent entrywise-nonnegative Neumann series $(I_d - G)^{-1} = \sum_{k=0}^\infty G^k$;
2. there exists a unique stationary $d$-variate linear Hawkes process $N$ on $\mathbb{R}$ with finite first-order intensity vector $r = (r_1, \dots, r_d)^\top \in (0, \infty)^d$, obeying the exact linear balance equation

    $$
    r = \mu + G r \iff r = (I_d - G)^{-1}\mu;
    $$

3. $N$ admits the Hawkes–Oakes cluster representation as a superposition of independent subcritical multitype Galton–Watson branching trees initiated by independent homogeneous Poisson immigrant streams of rates $\mu_1, \dots, \mu_d$.

**Derivation.** Taking expectations in the stationary conditional intensity equation via Campbell's theorem gives $r_i = \mu_i + \sum_j G_{ij} r_j = \mu_i + (G r)_i$. Because $G \ge 0$ and $\rho(G) < 1$, the multitype branching process with mean offspring matrix $G$ is subcritical, so each immigrant cluster has finite total expected size $((I_d - G)^{-1})_{ij}$ and the resulting cluster process is well-defined, stationary, and unique.

## Depends on

- [Linear multivariate Hawkes self- and mutually exciting spike process](linear-hawkes-spike-process.md)
- [Poisson process](../../../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Linear multivariate Hawkes self- and mutually exciting spike process](linear-hawkes-spike-process.md)
- [Poisson process](../../../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Sources

- A. G. Hawkes and D. Oakes, "A cluster process representation of a self-exciting process," *Journal of Applied Probability* 11(3) (1974), 493–503. <https://doi.org/10.2307/3212693>
- P. Brémaud and L. Massoulié, "Stability of nonlinear Hawkes processes," *Annals of Probability* 24(3) (1996), 1563–1588, Theorem 7. <https://doi.org/10.1214/aop/1065725193>
