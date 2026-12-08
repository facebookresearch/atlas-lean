# Adaptive cure law drives SIS to extinction

This page concerns a defender who does not know the infection rate of an SIS epidemic on a network but observes each node's infection level and raises that node's cure rate in response. It asks whether this adaptive cure law ends the infection and keeps the total infection over all time bounded.

**Model.** Nodes $v=1,\dots,n$ of a (possibly time-varying) directed contact graph with adjacency matrix $A(t)=(a_{vu}(t))$ are susceptible or infectious. Here $a_{vu}(t)=1$ if $u$ can infect $v$ at time $t$ and $a_{vu}(t)=0$ otherwise, and $i_v(t)$ is the probability that $v$ is infectious. Each infectious neighbor infects $v$ with probability per unit time $\gamma(t) \in [0,1]$, a bounded and measurable function of $t$, and $v$ is cured with probability per unit time $\beta_v(t) \ge 0$. In the individual-based mean-field (independence) approximation,

$$\frac{di_v}{dt}=\Bigl[1-\prod_{u}\bigl(1-\gamma(t)\,a_{vu}(t)\,i_u(t)\bigr)\Bigr]\bigl(1-i_v(t)\bigr)-\beta_v(t)\,i_v(t).$$

An initial configuration is the vector $i(0)=(i_1(0),\dots,i_n(0))\in[0,1]^n$. The infection dies out from it when $i_v(t)\to0$ as $t\to\infty$ for every node $v$. The cumulative infection is $\int_0^\infty\sum_{v=1}^ni_v(s)\,ds$.

**Theorem.** If each node raises its cure rate in proportion to its own infection level, starting from $\beta_v(0)=0$, according to $\frac{d\beta_v}{dt}=\rho\,i_v(t)$ with a constant $\rho>0$, then the infection dies out from every initial configuration, and the cumulative infection $\int_0^\infty\sum_{v=1}^ni_v(s)\,ds$ is finite.

The source also prints an explicit upper bound on the cumulative infection in terms of $n$, $\rho$, $\sum_vi_v(0)$ and $\gamma_m=\sup_t\gamma(t)$. This page does not state it because it is false: for two nodes with $\gamma\equiv0$, $i(0)=(1,1)$ and $\beta(0)=0$, the quantity $i_v+\beta_v^2/(2\rho)$ is constant, so $\int_0^\infty\sum_vi_v=2\sqrt{2/\rho}$, which exceeds the printed right-hand side $\sqrt2/\rho$ when $\rho>1/4$. The page keeps only the finiteness of the cumulative infection.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $1-\prod_u(1-\gamma a_{vu}i_u)\le\gamma\sum_ua_{vu}i_u$ and $1-i_v\le1$, the nonlinear system is bounded above by a linear comparison system. For the adaptive law, $\beta_v$ is non-decreasing and $\rho\int_0^\infty i_v=\beta_v(\infty)$; a Lyapunov-type estimate shows that the cure rates stay bounded, so $i_v$ is integrable, and uniform continuity then forces $i_v(t)\to0$ (Barbalat's lemma).

## Sources

- Shouhuai Xu, Wenlian Lu, Li Xu, Zhenxin Zhan, "Adaptive Epidemic Dynamics in Networks: Thresholds and Control", arXiv (2013). Theorem 3 and Proposition 1, Section 2.3.1. <https://doi.org/10.48550/arXiv.1311.2180>. Published version: ACM Transactions on Autonomous and Adaptive Systems 8(4) (2014), 1–19, <https://doi.org/10.1145/2555613>; locators above refer to the arXiv version.
