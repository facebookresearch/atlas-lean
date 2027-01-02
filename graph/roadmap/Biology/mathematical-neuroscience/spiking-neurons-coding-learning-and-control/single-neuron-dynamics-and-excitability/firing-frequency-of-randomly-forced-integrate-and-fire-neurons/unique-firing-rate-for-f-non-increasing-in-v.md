# Unique firing rate for F non-increasing in V

This page concerns a pacemaker neuron modelled as an integrate-and-fire neuron under ergodic forcing, whose voltage law $F$ is non-increasing in the potential. It asks whether the long-run number of spikes per unit time exists and is the same for almost every forcing path and every initial potential below the rest potential.

**Model.** The membrane potential $V(t)$ of a pacemaker neuron stays between a lower threshold $V_l$ and an upper (firing) threshold $V_u$, normalized to the unit interval; between spikes

$$\dot V(t) = F\big(\theta_0\cdot t,\, V(t)\big), \qquad V(t^+) = V_r \ \text{ whenever } V(t) = V_u,$$

with rest potential $V_r \in [V_l, V_u)$, where $t^+$ is the right-hand limit. The forcing is driven by a measure-preserving flow $\omega$ on a probability space $(\Theta, \mathcal{B}, \mu)$, written $\theta \mapsto \theta\cdot t$, and $\theta_0 \in \Theta$ is the initial state of the forcing, so the dynamics is a random dynamical system (RDS); $F: \Theta \times \mathbb{R} \to \mathbb{R}$ is bounded on $\Theta \times [0,1]$, uniformly Lipschitz in $V$ (there is $L > 0$ with $|F(\theta,V) - F(\theta,V')| \le L|V - V'|$ for all $\theta$, $V$, $V'$), and satisfies $F(\theta, V_l) \ge 0$. Identifying $[V_l, V_u)$ with the circle $\mathbb{R}/\mathbb{Z}$ makes the neuron a randomly forced circle flow; let $x_0$ be the initial potential and $t_n$ the time of the $n$-th spike from $(\theta_0, x_0)$, with $t_n = \infty$ when fewer than $n$ spikes occur.

**Theorem.** Suppose $(\Theta, \mathcal{B}, \mu, \omega)$ is ergodic. If $F$ is non-increasing in $V$, there is a real number $\nu$ such that for $\mu$-almost every $\theta_0$ and every $x_0 \in [V_l, V_r)$, $\lim_{n\to\infty} n/t_n = \nu$, a unique asymptotic firing frequency independent of the initial state.

## Depends on

- [Measure Preserving Flow](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/von-neumann-mean-ergodic-theorem/measure-preserving-flow.md): the forcing flow $\omega$ preserving $\mu$.
- [Is Ergodic](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/von-neumann-mean-ergodic-theorem/is-ergodic.md): the ergodicity hypothesis on the forcing flow.

## Proof depends on

- [Fibred rotation number of almost-monotone lifts](fibred-rotation-number-of-almost-monotone-lifts.md): the lift of the potential flow satisfies its hypotheses, and its rotation number is the firing rate.

## Expansion

This page is not ready: its statement rests on T. Jäger (arXiv:0903.4664), and the model and its hypotheses and the theorem have not yet been compared with that work. A good expansion compares each of them with the cited version at the cited locators (model equations (1.2) and (1.5) and Theorem 1.1 (Section 1), Section 2 and Figure 2.1), keeps what the source states, corrects or removes what it does not, and records the version and locators used.

## Sources

- T. Jäger, "Neuronal coding of pacemaker neurons -- A random dynamical systems approach", *Communications on Pure and Applied Analysis* 10 (2011), 995–1009, <https://doi.org/10.3934/cpaa.2011.10.995>. Preprint version: arXiv:0903.4664 (2009), model equations (1.2) and (1.5) and Theorem 1.1 (Section 1), Section 2 and Figure 2.1, <https://doi.org/10.48550/arXiv.0903.4664>.
