# SIS adaptive control to prescribed endemic level

This page concerns a defender who cannot or will not eliminate an SIS infection on a network but observes each node's infection level and adjusts the cure rates. It asks whether an adaptive cure law can hold the infection at a chosen level instead of driving it to zero.

**Model.** Nodes $v=1,\dots,n$ of a fixed directed contact graph with adjacency matrix $A=(a_{vu})$ are susceptible or infectious. Here $a_{vu}=1$ if $u$ can infect $v$ and $a_{vu}=0$ otherwise, with $a_{vv}=0$, and $i_v(t)$ is the probability that $v$ is infectious. Each infectious neighbor infects $v$ with a constant probability per unit time $\gamma \in [0,1]$, and $v$ is cured with probability per unit time $\beta_v(t) \ge 0$. The largest-modulus eigenvalue of $A$ is $\lambda_1$: among the eigenvalues $\lambda$ of $A$ (the roots of $\det(A-\lambda I_n)=0$), it is the one whose modulus $|\lambda|$ is largest; by the Perron–Frobenius theorem it is a real number. In the individual-based mean-field (independence) approximation with an added control input $w_v(t)$ at node $v$, the infection probabilities evolve by

$$\frac{di_v}{dt}=\Bigl[1-\prod_{u}\bigl(1-\gamma\,a_{vu}\,i_u(t)\bigr)\Bigr]\bigl(1-i_v(t)\bigr)-\beta_v(t)\,i_v(t)+w_v(t).$$

A prescribed endemic level is a chosen target value $i_v^*\in(0,1]$ of the infection probability of each node $v$, and steering the infection to it means $i_v(t)\to i_v^*$ as $t\to\infty$ for every $v$. The target cure rate of node $v$ is

$$\beta_v^*=\frac{\bigl[1-\prod_{u}\bigl(1-\gamma\,a_{vu}\,i_u^*\bigr)\bigr]\bigl(1-i_v^*\bigr)}{i_v^*}.$$

**Theorem.** A modified adaptive law can also steer the infection to a prescribed endemic level instead of zero. Precisely, let $\rho>0$ and $\eta>0$ be constants with $\eta+\min_v\beta_v^*>1+(1-\gamma)\lambda_1$, and let each node adjust its cure rate and control input by

$$\frac{d\beta_v}{dt}=\rho\,\bigl(i_v(t)-i_v^*\bigr)\,i_v(t),\qquad w_v(t)=\eta\,\bigl(i_v^*-i_v(t)\bigr).$$

Then $\lim_{t\to\infty}i_v(t)=i_v^*$ for every node $v$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Shouhuai Xu, Wenlian Lu, Li Xu, Zhenxin Zhan, "Adaptive Epidemic Dynamics in Networks: Thresholds and Control", arXiv (2013). Theorem 4, Section 2.3.2. <https://doi.org/10.48550/arXiv.1311.2180>. Published version: ACM Transactions on Autonomous and Adaptive Systems 8(4) (2014), 1–19, <https://doi.org/10.1145/2555613>; locators above refer to the arXiv version.
