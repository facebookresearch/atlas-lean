# Uniform firing rate for uniquely ergodic forcing

This page concerns an integrate-and-fire model of a pacemaker neuron whose voltage law $F$ is continuous and positive between the thresholds, driven by a uniquely ergodic flow on a compact metric space, such as quasiperiodic input. It asks whether the long-run spike timing holds from every initial condition, not only from almost every one, and whether it holds uniformly.

**Model.** The membrane potential $V(t)$ of a pacemaker neuron stays between a lower threshold $V_l$ and an upper (firing) threshold $V_u$, normalized to the unit interval; between spikes

$$\dot V(t) = F\big(\theta_0\cdot t,\, V(t)\big), \qquad V(t^+) = V_r \ \text{ whenever } V(t) = V_u,$$

with rest potential $V_r \in [V_l, V_u)$, where $t^+$ is the right-hand limit. The forcing is driven by a continuous measure-preserving flow $\omega$ on a probability space $(\Theta, \mathcal{B}, \mu)$, written $\theta \mapsto \theta\cdot t$, and $\theta_0 \in \Theta$ is the initial state of the forcing, so the dynamics is a random dynamical system (RDS); $F: \Theta \times \mathbb{R} \to \mathbb{R}$ is bounded on $\Theta \times [0,1]$, uniformly Lipschitz in $V$ (there is $L > 0$ with $|F(\theta,V) - F(\theta,V')| \le L|V - V'|$ for all $\theta$, $V$, $V'$), and satisfies $F(\theta, V_l) \ge 0$. Identifying $[V_l, V_u)$ with the circle $\mathbb{R}/\mathbb{Z}$ makes the neuron a randomly forced circle flow; let $x_0$ be the initial potential and $t_n$ the time of the $n$-th spike from $(\theta_0, x_0)$. A flow on a compact metric space is uniquely ergodic if it has exactly one invariant probability measure; then $\mu$ is that measure and $(\Theta, \mathcal{B}, \mu, \omega)$ is ergodic.

**Theorem.** Suppose $F(\theta, V) > 0$ for all $\theta \in \Theta$ and all $V \in [V_l, V_u]$, so in particular $F(\theta, V_r) > 0$ for all $\theta$. If moreover $\Theta$ is a compact metric space, $F$ is continuous, $F(\theta, V_u) > 0$ for all $\theta$ and $\omega$ is uniquely ergodic, the limit holds for every initial condition, uniformly in $(\theta_0, x_0)$: there is a real number $\nu$ such that $t_n/n \to \nu$ as $n \to \infty$, uniformly over all $(\theta_0, x_0) \in \Theta \times [V_l, V_u)$.

## Proof sketch

Without reset the voltage flow is a cocycle $\hat V_{t_1+t_2}(\theta, x) = \hat V_{t_2}(\theta\cdot t_1, \hat V_{t_1}(\theta, x))$; with reset and the circle identification, each spike is one full turn, so the spike count up to time $t$ is the integer part of the lifted angle and the firing frequency is the fibred rotation number. Positivity at the reset makes the time-$t$ maps order preserving (Proposition 4.2, stated there for $V_r = 0$ and $F(\theta, 0) > 0$). Because $\Theta \times [V_l, V_u]$ is compact and $F$ is continuous and positive there, $F$ has a positive lower bound, so every solution fires and the interspike intervals are bounded. This parallels Poincaré's theory for deterministic circle maps and Herman's for quasiperiodic forcing.

**Note.** The source states this result with positivity of $F$ only at $V_r$ and at $V_u$. Under that hypothesis alone a solution can rest at an equilibrium between the thresholds and never fire, for instance $V_l = V_r = 0$, $V_u = 1$ and $F(\theta, V) = \min((V - 1/2)^2, 1)$ from $x_0 = 1/2$. For this reason the page assumes positivity on all of $[V_l, V_u]$.

## Sources

- T. Jäger, "Neuronal coding of pacemaker neurons -- A random dynamical systems approach", *Communications on Pure and Applied Analysis* 10 (2011), 995–1009, <https://doi.org/10.3934/cpaa.2011.10.995>. Preprint version: arXiv:0903.4664 (2009), Theorem 1.2(b) (Section 1), <https://doi.org/10.48550/arXiv.0903.4664>.
