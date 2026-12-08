# Unique firing rate for F bounded away from zero

This page concerns an integrate-and-fire model of a pacemaker neuron under ergodic forcing in which the voltage law $F$ stays above a positive constant between the two thresholds. It asks whether the long-run mean time between spikes exists and is the same for almost every forcing path and every initial potential.

**Model.** The membrane potential $V(t)$ of a pacemaker neuron stays between a lower threshold $V_l$ and an upper (firing) threshold $V_u$, normalized to the unit interval; between spikes

$$\dot V(t) = F\big(\theta_0\cdot t,\, V(t)\big), \qquad V(t^+) = V_r \ \text{ whenever } V(t) = V_u,$$

with rest potential $V_r \in [V_l, V_u)$, where $t^+$ is the right-hand limit. The forcing is driven by a measure-preserving flow $\omega$ on a probability space $(\Theta, \mathcal{B}, \mu)$, written $\theta \mapsto \theta\cdot t$, and $\theta_0 \in \Theta$ is the initial state of the forcing, so the dynamics is a random dynamical system (RDS); $F: \Theta \times \mathbb{R} \to \mathbb{R}$ is bounded on $\Theta \times [0,1]$, uniformly Lipschitz in $V$ (there is $L > 0$ with $|F(\theta,V) - F(\theta,V')| \le L|V - V'|$ for all $\theta$, $V$, $V'$), and satisfies $F(\theta, V_l) \ge 0$. Identifying $[V_l, V_u)$ with the circle $\mathbb{R}/\mathbb{Z}$ makes the neuron a randomly forced circle flow; let $x_0$ be the initial potential and $t_n$ the time of the $n$-th spike from $(\theta_0, x_0)$.

**Theorem.** Suppose $(\Theta, \mathcal{B}, \mu, \omega)$ is ergodic and there is a constant $c > 0$ with $F(\theta, V) \ge c$ for all $\theta \in \Theta$ and all $V \in [V_l, V_u]$, so in particular $F(\theta, V_r) > 0$ for all $\theta$; then there is $\nu$ with $\lim_{n\to\infty} t_n/n = \nu$ for $\mu$-a.e. $\theta_0$ and all $x_0 \in [V_l, V_u)$. Here $\nu$ is a real number, the asymptotic mean time between spikes.

## Proof sketch

Without reset the voltage flow is a cocycle $\hat V_{t_1+t_2}(\theta, x) = \hat V_{t_2}(\theta\cdot t_1, \hat V_{t_1}(\theta, x))$; with reset and the circle identification, each spike is one full turn, so the spike count up to time $t$ is the integer part of the lifted angle and the firing frequency is the fibred rotation number. Positivity at the reset makes the time-$t$ maps order preserving (Proposition 4.2, stated there for $V_r = 0$ and $F(\theta, 0) > 0$), so the rotation number exists and is independent of $x_0$. Because $F \ge c$ and $F$ is bounded, every interspike interval is finite and bounded, so the rotation number is positive and finite and $\nu$ is its inverse. Without positivity at the reset two solutions can change order (the source's Figure 2.1). The result gives a rigorous rate code for pacemaker neurons under random or quasiperiodic input.

**Note.** The source states this result with only $F(\theta, V_r) > 0$ for all $\theta$. Under that hypothesis alone a solution can tend to an equilibrium below $V_u$ and never fire, for instance $V_l = V_r = 0$, $V_u = 1$ and $F(\theta, V) = 1/2 - V$ from $x_0 = 0$, so $t_1$ is infinite. For this reason the page assumes the lower bound $c$.

## Sources

- T. Jäger, "Neuronal coding of pacemaker neurons -- A random dynamical systems approach", *Communications on Pure and Applied Analysis* 10 (2011), 995–1009, <https://doi.org/10.3934/cpaa.2011.10.995>. Preprint version: arXiv:0903.4664 (2009), Theorem 1.2(a) (Section 1), <https://doi.org/10.48550/arXiv.0903.4664>.
