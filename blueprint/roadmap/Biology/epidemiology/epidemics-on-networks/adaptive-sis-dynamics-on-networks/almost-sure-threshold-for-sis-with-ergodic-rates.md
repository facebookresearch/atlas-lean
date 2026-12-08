# Almost-sure threshold for SIS with ergodic rates

This page asks when an SIS infection on a fixed contact network dies out when all nodes share one cure rate and the infection rate and the cure rate are random processes in time. It compares the largest eigenvalue of the network with the ratio of the mean values of the two rates.

**Model.** Nodes $v=1,\dots,n$ of a directed contact graph with adjacency matrix $A(t)=(a_{vu}(t))$ are susceptible or infectious. Here $a_{vu}(t)=1$ if $u$ can infect $v$ at time $t$ and $a_{vu}(t)=0$ otherwise, and $i_v(t)$ is the probability that $v$ is infectious. Each infectious neighbor infects $v$ with probability per unit time $\gamma(t) \in [0,1]$, and $v$ is cured with probability per unit time $\beta_v(t) \ge 0$. Both may vary in time, and both are bounded and measurable functions of $t$. In the individual-based mean-field (independence) approximation,

$$\frac{di_v}{dt}=\Bigl[1-\prod_{u}\bigl(1-\gamma(t)\,a_{vu}(t)\,i_u(t)\bigr)\Bigr]\bigl(1-i_v(t)\bigr)-\beta_v(t)\,i_v(t),$$

which is dominated by the linear comparison system $\dot x=(\gamma(t)A(t)-\operatorname{diag}\beta_v(t))\,x$.

An initial configuration is the vector $i(0)=(i_1(0),\dots,i_n(0))\in[0,1]^n$. The infection dies out from it when $i_v(t)\to0$ as $t\to\infty$ for every node $v$.

The time averages of the rates are $\bar\gamma=\lim_{t\to\infty}\frac1t\int_{t_0}^{t_0+t}\gamma(s)\,ds$ and $\bar\beta=\lim_{t\to\infty}\frac1t\int_{t_0}^{t_0+t}\beta(s)\,ds$. The dichotomy for deterministic rates says: if $\lambda_1<\bar\beta/\bar\gamma$, the infection dies out from every initial configuration; if $\lambda_1>\bar\beta/\bar\gamma$, it does not die out from some initial configurations. When $\beta(t)$ and $\gamma(t)$ are stationary processes, their stationary means $\mathbb E\beta(0)$ and $\mathbb E\gamma(0)$ are the expectations of $\beta(0)$ and $\gamma(0)$ under the stationary distributions, and uniform almost-sure convergence means that, almost surely, the time averages converge to these means uniformly in $t_0$.

**Theorem.** Suppose all nodes share the cure rate $\beta(t)$ and the topology is fixed, $A(t)=A$, with largest-modulus eigenvalue $\lambda_1$ of $A$. If $\beta(t)$ and $\gamma(t)$ are ergodic stationary processes whose time averages converge uniformly almost surely, the same dichotomy holds almost surely with $\bar\beta,\bar\gamma$ replaced by their stationary means $\mathbb E\beta(0)$, $\mathbb E\gamma(0)$: almost surely, if $\lambda_1<\mathbb E\beta(0)/\mathbb E\gamma(0)$ the infection dies out from every initial configuration, and if $\lambda_1>\mathbb E\beta(0)/\mathbb E\gamma(0)$ it does not die out from some initial configurations.

## Depends on

- [Spectral radius and die-out of SIS epidemics](../../stochastic-epidemic-models/sis-extinction-times-on-finite-graphs/prob-ne-empty-le.md)

## Proof depends on

- [Time-averaged spectral threshold for network SIS](time-averaged-spectral-threshold-for-network-sis.md)

## Sources

- Shouhuai Xu, Wenlian Lu, Li Xu, Zhenxin Zhan, "Adaptive Epidemic Dynamics in Networks: Thresholds and Control", arXiv (2013). Corollary 1, Section 2.2. <https://doi.org/10.48550/arXiv.1311.2180>. Published version: ACM Transactions on Autonomous and Adaptive Systems 8(4) (2014), 1–19, <https://doi.org/10.1145/2555613>; locators above refer to the arXiv version.
