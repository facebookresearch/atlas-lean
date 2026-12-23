# Unique asymptotic firing frequency of integrate-and-fire neurons under ergodic forcing

**Model.** The membrane potential $V(t)$ of a pacemaker neuron stays between a lower threshold $V_l$ and an upper (firing) threshold $V_u$, normalized to the unit interval; between spikes

$$\dot V(t) = F\big(\theta_0\cdot t,\, V(t)\big), \qquad V(t^+) = V_r \ \text{ whenever } V(t) = V_u,$$

with rest potential $V_r \in [V_l, V_u)$. The forcing is driven by a measure-preserving flow $\omega$ on a probability space $(\Theta, \mathcal{B}, \mu)$, written $\theta \mapsto \theta\cdot t$, so the dynamics is a random dynamical system (RDS); $F: \Theta \times \mathbb{R} \to \mathbb{R}$ is bounded on $\Theta \times [0,1]$, uniformly Lipschitz in $V$, and satisfies $F(\theta, V_l) \ge 0$. Identifying $[V_l, V_u)$ with the circle $\mathbb{R}/\mathbb{Z}$ makes the neuron a randomly forced circle flow; let $t_n$ be the time of the $n$-th spike from $(\theta_0, x_0)$, with $t_n = \infty$ when there are fewer than $n$ spikes.

**Theorem.** Suppose $(\Theta, \mathcal{B}, \mu, \omega)$ is ergodic.
1. If $F$ is non-increasing in $V$, there is a real number $\nu$ such that for $\mu$-almost every $\theta_0$ and every $x_0 \in [V_l, V_r)$,

$$\lim_{n\to\infty}\frac{n}{t_n} = \nu,$$

a unique asymptotic firing frequency independent of the initial state.
2. If instead $F(\theta, V_r) > 0$ for all $\theta$, then there is $\nu \ge 0$ with $\lim_{n\to\infty} n/t_n = \nu$ (equivalently $t_n/n \to 1/\nu$ when $\nu > 0$) for $\mu$-a.e. $\theta_0$ and all $x_0 \in [V_l, V_u)$. If moreover $\Theta$ is a compact metric space, $F$ is continuous, $F(\theta, V_u) > 0$ for all $\theta$ and $\omega$ is uniquely ergodic, the limit holds for every initial condition, uniformly in $(\theta_0, x_0)$.

The proofs rest on a fibred rotation number (the source's Theorem 3.1). Let $(\Theta,\mathcal B,\mu,\omega)$ be ergodic and let $\Psi(t,\theta,x)=(\theta\cdot t,\psi_t(\theta,x))$ be a measurable random dynamical system on $\Theta\times\mathbb R$, not necessarily continuous, with the cocycle property $\psi_{t_1+t_2}(\theta,x)=\psi_{t_2}(\theta\cdot t_1,\psi_{t_1}(\theta,x))$. Assume (3.4) $\psi_t(\theta,x+1)=\psi_t(\theta,x)+1$ for all $t,\theta,x$, so that $\Psi$ lifts a randomly forced circle flow; (3.5) there is $C\ge0$ with $\psi_t(\theta,x)\le\psi_t(\theta,x')+C$ for all $t,\theta$ and $x\le x'$ (almost monotonicity); and (3.6) there is $\eta\ge0$ with $|\psi_t(\theta,x)-x|\le\eta$ for all $t\in[0,1]$, $\theta\in\Theta$ and $x\in\mathbb R$. Then there are $\rho\in\mathbb R$ and a set $\Theta_0$ of full measure with $\lim_{t\to\infty}(\psi_t(\theta,x)-x)/t=\rho$ for all $(\theta,x)\in\Theta_0\times\mathbb R$. The bound (3.6) cannot be dropped: on $\Theta=\mathbb R/\mathbb Z$ with Lebesgue measure and $\theta\cdot t=\theta+t$, let $g(\theta)=1/\operatorname{dist}(\theta,\mathbb Z)$ for $\theta\notin\mathbb Z$ and $g=0$ on $\mathbb Z$; then $\psi_t(\theta,x)=x+g(\theta+t)-g(\theta)$ satisfies the cocycle property, (3.4) and (3.5) with $C=0$, but $(\psi_t(\theta,x)-x)/t$ is unbounded as $t\to\infty$ along times with $\theta+t$ close to $\mathbb Z$ and tends to $0$ along $\theta+t\in\tfrac12+\mathbb Z$, so it has no limit for any $\theta$. (The source's quantifier in (3.5) prints a stray circle factor, $\mathbb T\,\mathbb T^1\,\Theta\times\mathbb R^2$; the range meant is all $t$, $\theta$ and $x\le x'$.)

## Proof sketch

Without reset the voltage flow is a cocycle $\hat V_{t_1+t_2}(\theta, x) = \hat V_{t_2}(\theta\cdot t_1, \hat V_{t_1}(\theta, x))$; with reset and the circle identification, each spike is one full turn, so the spike count up to time $t$ is the integer part of the lifted angle and the firing frequency is the fibred rotation number. Positivity at the reset makes the time-$t$ maps order preserving (Proposition 4.2, stated there for $V_r = 0$ and $F(\theta, 0) > 0$); a non-increasing $F$ makes them almost monotone (Proposition 5.1), i.e. (3.5) holds with $C = V_r/(1 - V_r) + 1$, which is the hypothesis the argument needs for the rotation number to exist and to be independent of $x_0$. Without positivity at the reset two solutions can change order even when $F$ is non-increasing (the source's Figure 2.1). This parallels Poincaré's theory for deterministic circle maps and Herman's for quasiperiodic forcing. The result gives a rigorous rate code for pacemaker neurons under random or quasiperiodic input.

## Sources

- T. Jäger, "Neuronal coding of pacemaker neurons -- A random dynamical systems approach", *Communications on Pure and Applied Analysis* 10 (2011), 995–1009, <https://doi.org/10.3934/cpaa.2011.10.995>. Preprint version: arXiv:0903.4664 (2009), model equations (Section 1), Theorems 1.1 and 1.2, Theorem 3.1 (Section 3), Proposition 4.2 (Section 4), Proposition 5.1 (Section 5), <https://doi.org/10.48550/arXiv.0903.4664>.
