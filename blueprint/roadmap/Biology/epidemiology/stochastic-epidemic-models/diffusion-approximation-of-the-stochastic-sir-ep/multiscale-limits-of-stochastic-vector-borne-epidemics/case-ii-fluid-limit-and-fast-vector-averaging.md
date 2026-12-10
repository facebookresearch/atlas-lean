# Case II fluid limit and fast-vector averaging

This page concerns the deterministic large-population limit of a stochastic host–vector SIS epidemic in which vectors evolve much faster than hosts (Case II). It asks how the fast vector component behaves and which ODE the host fraction follows as the host population grows.

**Model.** A population of $n$ hosts and about $C_0n$ vectors ($C_0>0$ a constant) evolves as a continuous-time Markov chain: infected hosts $I_h$ recover (back to susceptible) at rate $\gamma_h^n$; susceptible hosts are infected by infected vectors at rate $\beta_h^n$ per vector-density unit; susceptible vectors are infected by infected hosts at rate $\beta_v^n$; vectors are born susceptible and die at the common rate $\gamma_v^n$. Here $I_h$, $S_v$, $I_v$ are the numbers of infected hosts, susceptible vectors and infected vectors. Write $\bar I^n_h=I_h/n$, $\bar I^n_v=I_v/n$, $\bar S^n_v=S_v/n$.

**Scaling.** *Case II* (fast vectors): $\beta_h^n\to\beta_h$, $\gamma_h^n\to\gamma_h$, but $\beta_v^n/\alpha(n)\to\beta_v$, $\gamma_v^n/\alpha(n)\to\gamma_v$, for positive constants $\beta_h,\gamma_h,\beta_v,\gamma_v$ and a scaling function $\alpha(n)$ with $\alpha(n)/\sqrt n\to\infty$, $\alpha(n)/n\to0$.

**Convergence.** The initial fractions converge in $L^1$ to $(i_h(0),i_v(0))$, constants with $0\le i_h(0)\le1$ and $0\le i_v(0)\le C_0$, when $\mathbb E\big[|(\bar I^n_h(0),\bar I^n_v(0))-(i_h(0),i_v(0))|\big]\to0$. The host fraction converges, $\bar I^n_h\to i_h$, when $\mathbb E\big[\sup_{0\le s\le t}|\bar I^n_h(s)-i_h(s)|\big]\to0$ as $n\to\infty$ for every $t\ge0$.

**Occupation measure.** The occupation measure $\Gamma^n$ of $(\bar S^n_v,\bar I^n_v)$ is the random measure on $[0,\infty)\times\mathbb R_+^2$ with $\Gamma^n([0,t]\times E)=\int_0^t\mathbf 1\{(\bar S^n_v(s),\bar I^n_v(s))\in E\}\,ds$ for Borel sets $E\subset\mathbb R_+^2$. It concentrates on a curve $s\mapsto y(s)\in\mathbb R_+^2$ when, for every $t\ge0$ and every bounded continuous function $f$ on $[0,t]\times\mathbb R_+^2$, $\int_{[0,t]\times\mathbb R_+^2}f\,d\Gamma^n\to\int_0^tf(s,y(s))\,ds$ in probability as $n\to\infty$. That is, $\Gamma^n$ on $[0,t]\times\mathbb R_+^2$ converges weakly to $ds$ times the Dirac measure at $y(s)$. In the theorem, $y(s)$ is the vector quasi-equilibrium below, evaluated at $i_h=i_h(s)$.

**Theorem.** If the initial fractions $(\bar I^n_h(0),\bar I^n_v(0))$ converge in $L^1$ to $(i_h(0),i_v(0))$, the vector component equilibrates instantaneously: the occupation measure of $(\bar S^n_v,\bar I^n_v)$ concentrates on $\big(\frac{C_0\gamma_v}{\beta_vi_h+\gamma_v},\frac{C_0\beta_vi_h}{\beta_vi_h+\gamma_v}\big)$, and $\bar I^n_h\to i_h$, where $i_h$ is the solution with initial value $i_h(0)$ of

$$\dot i_h=\frac{C_0\beta_h\beta_v\,i_h(1-i_h)}{\beta_vi_h+\gamma_v}-\gamma_hi_h .$$

## Expansion

In Case II vectors turn over $\alpha(n)$ times faster, so averaging over the fast vector dynamics (a stochastic averaging principle) replaces $i_v$ by its quasi-equilibrium given the current host level, reducing the system to a single logistic-type ODE.

## Depends on

None.

## Proof depends on

None.

## Sources

- Xin Liu, Anuj Mubayi, Dominik Reinhold, Liu Zhu, "Approximation Methods for Analyzing Multiscale Stochastic Vector-borne Epidemic Models", arXiv:1806.03778: Theorem 3.3. <https://doi.org/10.48550/arXiv.1806.03778> Published version: Mathematical Biosciences 309 (2019) 42–65, <https://doi.org/10.1016/j.mbs.2019.01.003>.
