# Unique firing rate for F positive at the reset

This page concerns an integrate-and-fire model of a pacemaker neuron under ergodic forcing in which the voltage law $F$ is non-negative and positive at the reset potential. It asks whether the long-run firing rate exists and is the same for almost every forcing path and every initial potential.

**Model.** The membrane potential $V(t)$ of a pacemaker neuron stays between a lower threshold $V_l$ and an upper (firing) threshold $V_u$, normalized to the unit interval; between spikes

$$\dot V(t) = F\big(\theta_0\cdot t,\, V(t)\big), \qquad V(t^+) = V_r \ \text{ whenever } V(t) = V_u,$$

with rest potential $V_r \in [V_l, V_u)$, where $t^+$ is the right-hand limit. The forcing is driven by a measure-preserving flow $\omega$ on a probability space $(\Theta, \mathcal{B}, \mu)$, written $\theta \mapsto \theta\cdot t$, and $\theta_0 \in \Theta$ is the initial state of the forcing, so the dynamics is a random dynamical system (RDS); $F: \Theta \times \mathbb{R} \to \mathbb{R}$ is bounded on $\Theta \times [0,1]$, uniformly Lipschitz in $V$ (there is $L > 0$ with $|F(\theta,V) - F(\theta,V')| \le L|V - V'|$ for all $\theta$, $V$, $V'$), and satisfies $F(\theta, V_l) \ge 0$. Identifying $[V_l, V_u)$ with the circle $\mathbb{R}/\mathbb{Z}$ makes the neuron a randomly forced circle flow; let $x_0$ be the initial potential and $t_n$ the time of the $n$-th spike from $(\theta_0, x_0)$.

Let $N(t)$ be the number of spikes up to time $t$ from $(\theta_0, x_0)$, with $t_n = \infty$ when fewer than $n$ spikes occur. Write $\hat V_t(\theta, x)$ for the lift of the potential flow to $\mathbb{R}$ that adds $1$ at each spike, so that $N(t)$ is the number of integers in $[x_0, \hat V_t(\theta_0, x_0)]$.

**Theorem.** Suppose $(\Theta, \mathcal{B}, \mu, \omega)$ is ergodic, $F \ge 0$ and $F(\theta, V_r) > 0$ for all $\theta \in \Theta$. Then there is $\rho \ge 0$, the fibred rotation number $\rho = \lim_{t\to\infty} \hat V_t(\theta_0, x_0)/t$, such that for $\mu$-a.e. $\theta_0$ and all $x_0 \in [V_l, V_u)$ the firing rate $N(t)/t$ converges to $\rho$ as $t \to \infty$; equivalently $t_n/n \to 1/\rho \in (0, \infty]$ as $n \to \infty$.

## Depends on

- [Measure Preserving Flow](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/von-neumann-mean-ergodic-theorem/measure-preserving-flow.md): the forcing flow $\omega$ preserving $\mu$.
- [Is Ergodic](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/von-neumann-mean-ergodic-theorem/is-ergodic.md): the ergodicity hypothesis on the forcing flow.

## Proof depends on

- [Fibred rotation number of almost-monotone lifts](fibred-rotation-number-of-almost-monotone-lifts.md): the lift of the potential flow satisfies its hypotheses, and its rotation number is the firing rate.

## Expansion

This page is not ready: its statement rests on T. Jäger (arXiv:0903.4664), and the model and its hypotheses, the definitions of the spike count $N(t)$ and of the lift $\hat V_t$, and the theorem, including the hypothesis $F \ge 0$ and the limits $N(t)/t \to \rho$ and $t_n/n \to 1/\rho \in (0, \infty]$ have not yet been compared with that work. A good expansion compares each of them with the cited version at the cited locators (model equations (1.2) and (1.5), the paragraph before Theorem 1.2 ($F \ge 0$) and Theorem 1.2(a) (Section 1), Remark 4.1(a) and Proposition 4.2 (Section 4)), keeps what the source states, corrects or removes what it does not, and records the version and locators used.

## Sources

- T. Jäger, "Neuronal coding of pacemaker neurons -- A random dynamical systems approach", *Communications on Pure and Applied Analysis* 10 (2011), 995–1009, <https://doi.org/10.3934/cpaa.2011.10.995>. Preprint version: arXiv:0903.4664 (2009), model equations (1.2) and (1.5), the paragraph before Theorem 1.2 ($F \ge 0$) and Theorem 1.2(a) (Section 1), Remark 4.1(a) and Proposition 4.2 (Section 4), <https://doi.org/10.48550/arXiv.0903.4664>.
