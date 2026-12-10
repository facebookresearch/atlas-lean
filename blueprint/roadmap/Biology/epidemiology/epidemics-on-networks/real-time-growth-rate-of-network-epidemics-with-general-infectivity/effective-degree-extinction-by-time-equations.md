# Effective-degree extinction-by-time equations

This page concerns the probability that the branching process approximating the early Markovian SIR epidemic on a configuration-model network has died out by time $t$. It treats this probability as a function of the effective degree of the single initial infective, and gives the differential equations that it satisfies.

Consider the Markovian SIR epidemic on a configuration-model network with degree $D$ (maximum degree $k_{\max} \ge 1$, mean $\mu_D > 0$, $p_k=\mathbb P(D=k)$): infection passes along each edge from an infective to a susceptible neighbour at rate $\tau > 0$, and infectives recover at rate $\gamma > 0$. Let $\tilde D$ be the size-biased degree, $\tilde p_k=\mathbb P(\tilde D=k)=\mu_D^{-1}kp_k$. As the population size tends to infinity the early epidemic is a continuous-time multitype branching process whose type $k \in \{0, 1, \dots, k_{\max}\}$ is an infective's **effective degree** (number of susceptible neighbours). A type-$k$ individual has an event at rate $\omega_k=\gamma+\tau k > 0$; it recovers with probability $\gamma/\omega_k$, and otherwise (which occurs only for $k \ge 1$) becomes type $k-1$ and creates a new infective of type $l$ with probability $\tilde p_{l+1}$.

For each type $j\in\{0,1,\dots,k_{\max}\}$, let $Z^{(j)}(t)$ be the number of infectives at time $t$ in the process started at time $0$ from one infective of type $j$. Let $\pi_j(t)=\mathbb P(Z^{(j)}(t)=0)$ be the probability that this process is extinct at time $t$. So $\pi_{k-1}(t)$ and $\pi_l(t)$ in the equations below are these extinction probabilities for initial types $k-1$ and $l$.

**Theorem (extinction by time $t$).** The probabilities $\pi_k(t)=\mathbb P(Z^{(k)}(t)=0)$, with $\pi_k(0)=0$, satisfy the zero-type boundary equation $\frac{d\pi_0}{dt} = -\gamma\pi_0 + \gamma$ (so $\pi_0(t) = 1 - e^{-\gamma t}$, as a type-$0$ infective has no susceptible neighbours and simply recovers at rate $\gamma$), and for $k = 1, \dots, k_{\max}$ solve

$$\frac{d\pi_k}{dt}=-(\gamma+\tau k)\pi_k+\gamma+\tau k\,\pi_{k-1}\sum_{l=0}^{k_{\max}-1}\tilde p_{l+1}\pi_l .$$

## Expansion

The extinction equations are the Kolmogorov backward equations $\dot\pi_k=\omega_k(P_k(\boldsymbol\pi)-\pi_k)$. Here $\boldsymbol\pi=(\pi_0,\dots,\pi_{k_{\max}})^\top$, and $P_k(\mathbf s)=\frac{\gamma}{\omega_k}+\frac{\tau k}{\omega_k}s_{k-1}\sum_{l=0}^{k_{\max}-1}\tilde p_{l+1}s_l$ for $k\ge1$, with $P_0\equiv1$, is the offspring generating function of a type-$k$ individual. These results hold for any number of initial infectives, not only in the large-outbreak regime.

## Sources

- F. Ball and T. House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", Journal of Mathematical Biology 75(3) (2017) 577–619, <https://doi.org/10.1007/s00285-016-1092-3>, PMCID PMC5532454. Section 7, Eqs. (7.1)–(7.2).
