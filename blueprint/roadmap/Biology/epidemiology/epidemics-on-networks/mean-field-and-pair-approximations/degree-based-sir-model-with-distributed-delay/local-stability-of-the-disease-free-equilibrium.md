# Local stability of the disease-free equilibrium

This page asks when the disease-free state of the degree-based SIR model with births, deaths and a distributed infectivity delay on an uncorrelated contact network is locally stable. The answer is given in terms of the basic reproduction number of the model.

**Model.** On an uncorrelated contact network with degree distribution $P(k)$, $k = 1, \dots, n$, mean degree $\langle k\rangle = \sum_k kP(k)$ and second moment $\langle k^2\rangle = \sum_k k^2 P(k)$, let $S_k(t)$, $I_k(t)$, $R_k(t)$ be the susceptible, infected and removed fractions of degree-$k$ nodes, $S_k + I_k + R_k = 1$. Put $a_k = kP(k)/\langle k\rangle$ and let

$$\theta(t) = \sum_{k=1}^n a_k I_k(t)$$

be the probability that a random edge points to an infected node. Infectiousness varies with time since infection through a kernel $f \ge 0$ on $[0, \infty)$ with $\int_0^\infty f < \infty$. With birth and death rate $\mu > 0$, transmission rate $\beta > 0$ and removal rate $\gamma > 0$,

$$\dot S_k = \mu - \mu S_k - \beta k S_k \int_0^\infty f(\tau) e^{-(\mu+\gamma)\tau}\, \theta(t-\tau)\, d\tau, \qquad \dot I_k = \beta k S_k \int_0^\infty f(\tau) e^{-(\mu+\gamma)\tau}\, \theta(t-\tau)\, d\tau - (\mu + \gamma) I_k,$$

for $k = 1, \dots, n$, where $e^{-(\mu+\gamma)\tau}$ is the probability of remaining alive and infectious for time $\tau$. Let

$$\hat f = \int_0^\infty f(\tau) e^{-(\mu+\gamma)\tau}\, d\tau, \qquad \mathcal R_0 = \frac{\beta\, \hat f}{\mu + \gamma}\, \frac{\langle k^2\rangle}{\langle k\rangle}.$$

Here $\mathcal R_0$ is the basic reproduction number of the model. The disease-free equilibrium $E_0$ is the state with $S_k = 1$ and $I_k = 0$ for every $k = 1, \dots, n$. It is an equilibrium of the model.

**Theorem.** $E_0$ is locally asymptotically stable if $\mathcal R_0 < 1$ and unstable if $\mathcal R_0 > 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

For local stability at $E_0$, the linearization has $n$ eigenvalues $-\mu$, $n - 1$ eigenvalues $-(\mu+\gamma)$, and one more root $\Lambda$ of

$$\Lambda + \mu + \gamma = \beta \frac{\langle k^2\rangle}{\langle k\rangle} \int_0^\infty f(\tau) e^{-(\Lambda + \mu+\gamma)\tau}\, d\tau .$$

The real function $\varphi(x) = x - (\mu+\gamma)\bigl[\mathcal R_0 \hat f^{-1}\int_0^\infty f e^{-(x+\mu+\gamma)\tau}\,d\tau - 1\bigr]$ is increasing with $\varphi(0) = -(\mu+\gamma)(\mathcal R_0 - 1)$, so there is a positive real root iff $\mathcal R_0 > 1$. When $\mathcal R_0 < 1$, a root with nonnegative real part is impossible because the right side then has real part below $\mu + \gamma$.

## Sources

- C. Huang, J. Cao, F. Wen, X. Yang, "Stability Analysis of SIR Model with Distributed Delay on Complex Networks", *PLoS ONE* 11(8) (2016) e0158813, Theorem 2. <https://doi.org/10.1371/journal.pone.0158813> (PMC4973911).
