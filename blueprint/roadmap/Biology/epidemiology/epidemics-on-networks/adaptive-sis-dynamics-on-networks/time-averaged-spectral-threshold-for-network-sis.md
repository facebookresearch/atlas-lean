# Time-averaged spectral threshold for network SIS

This page asks when an SIS infection on a fixed contact network dies out when all nodes share one cure rate and both the infection rate and the cure rate vary in time. It compares the largest eigenvalue of the network with the ratio of the long-run time averages of the two rates.

**Model.** Nodes $v=1,\dots,n$ of a (possibly time-varying) directed contact graph with adjacency matrix $A(t)=(a_{vu}(t))$ are susceptible or infectious. Here $a_{vu}(t)=1$ if $u$ can infect $v$ at time $t$ and $a_{vu}(t)=0$ otherwise, and $i_v(t)$ is the probability that $v$ is infectious. Each infectious neighbor infects $v$ with probability per unit time $\gamma(t) \in [0,1]$, and $v$ is cured with probability per unit time $\beta_v(t) \ge 0$. Both may vary in time (adaptive attack and defense), and both are bounded and measurable functions of $t$. In the individual-based mean-field (independence) approximation,

$$\frac{di_v}{dt}=\Bigl[1-\prod_{u}\bigl(1-\gamma(t)\,a_{vu}(t)\,i_u(t)\bigr)\Bigr]\bigl(1-i_v(t)\bigr)-\beta_v(t)\,i_v(t),$$

which is dominated by the linear comparison system $\dot x=(\gamma(t)A(t)-\operatorname{diag}\beta_v(t))\,x$.

An initial configuration is the vector $i(0)=(i_1(0),\dots,i_n(0))\in[0,1]^n$. The infection dies out from it when $i_v(t)\to0$ as $t\to\infty$ for every node $v$.

When the topology is fixed, $A(t)=A$ for all $t$, $\lambda_1$ denotes the largest-modulus eigenvalue of $A$: among the eigenvalues $\lambda$ of $A$ (the roots of $\det(A-\lambda I_n)=0$), it is the one whose modulus $|\lambda|$ is largest. By the Perron–Frobenius theorem, $\lambda_1$ is a real number.

The time averages of the infection and cure rates are

$$\bar\gamma=\lim_{t\to\infty}\frac1t\int_{t_0}^{t_0+t}\gamma(s)\,ds,\qquad \bar\beta=\lim_{t\to\infty}\frac1t\int_{t_0}^{t_0+t}\beta(s)\,ds.$$

**Theorem.** Suppose all nodes share the cure rate $\beta(t)$ and the topology is fixed, $A(t)=A$, with largest-modulus eigenvalue $\lambda_1$ of $A$, and suppose the time averages $\bar\gamma$ and $\bar\beta$ exist uniformly in $t_0$. If $\lambda_1<\bar\beta/\bar\gamma$, the infection dies out from every initial configuration; if $\lambda_1>\bar\beta/\bar\gamma$, it does not die out from some initial configurations.

## Depends on

- [Spectral radius and die-out of SIS epidemics](../../stochastic-epidemic-models/sis-extinction-times-on-finite-graphs/prob-ne-empty-le.md)

## Proof depends on

None.

## Expansion

Since $1-\prod_u(1-\gamma a_{vu}i_u)\le\gamma\sum_ua_{vu}i_u$ and $1-i_v\le1$, the nonlinear system is bounded above by the linear time-varying comparison system, so die-out of the latter implies die-out of the former. With a common cure rate and fixed topology the comparison system is $\dot x=(\gamma(t)A-\beta(t)I)x$, whose solution is $x(t)=\exp\bigl(A\int_0^t\gamma-I\int_0^t\beta\bigr)x(0)$ because the two matrices commute; it decays iff $\lambda_1\int_0^t\gamma-\int_0^t\beta\to-\infty$, i.e. iff $\lambda_1\bar\gamma<\bar\beta$, and the reverse inequality makes the Perron component grow, which near zero transfers to the nonlinear system.

## Sources

- Shouhuai Xu, Wenlian Lu, Li Xu, Zhenxin Zhan, "Adaptive Epidemic Dynamics in Networks: Thresholds and Control", arXiv (2013). Theorem 2, Section 2.2. <https://doi.org/10.48550/arXiv.1311.2180>. Published version: ACM Transactions on Autonomous and Adaptive Systems 8(4) (2014), 1–19, <https://doi.org/10.1145/2555613>; locators above refer to the arXiv version.
