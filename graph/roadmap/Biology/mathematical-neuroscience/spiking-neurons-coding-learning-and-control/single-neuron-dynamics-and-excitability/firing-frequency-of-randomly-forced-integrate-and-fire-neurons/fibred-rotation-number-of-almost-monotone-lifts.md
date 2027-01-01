# Fibred rotation number of almost-monotone lifts

This page concerns random dynamical systems on the real line that lift randomly forced circle flows over an ergodic base flow, where the flows may be discontinuous and only almost monotone. It asks when the fibred rotation number, the mean speed of the lifted angle, exists and does not depend on the fibre or on the starting point.

**Setting.** Let $(\Theta,\mathcal B,\mu)$ be a probability space with a flow $\omega$ that preserves $\mu$, written $\theta\mapsto\theta\cdot t$. Let $\Psi(t,\theta,x)=(\theta\cdot t,\psi_t(\theta,x))$ be a measurable random dynamical system on $\Theta\times\mathbb R$, not necessarily continuous, with the cocycle property $\psi_{t_1+t_2}(\theta,x)=\psi_{t_2}(\theta\cdot t_1,\psi_{t_1}(\theta,x))$. Consider the conditions (3.4) $\psi_t(\theta,x+1)=\psi_t(\theta,x)+1$ for all $t,\theta,x$, so that $\Psi$ lifts a randomly forced circle flow; (3.5) there is $C\ge0$ with $\psi_t(\theta,x)\le\psi_t(\theta,x')+C$ for all $t,\theta$ and $x\le x'$ (almost monotonicity); and (3.6) there is $\eta\ge0$ with $|\psi_t(\theta,x)-x|\le\eta$ for all $t\in[0,1]$, $\theta\in\Theta$ and $x\in\mathbb R$.

**Theorem.** Suppose $(\Theta,\mathcal B,\mu,\omega)$ is ergodic and $\Psi$ satisfies (3.4), (3.5) and (3.6). Then there are $\rho\in\mathbb R$ and a set $\Theta_0$ of full measure with $\lim_{t\to\infty}(\psi_t(\theta,x)-x)/t=\rho$ for all $(\theta,x)\in\Theta_0\times\mathbb R$.

## Depends on

- [Measure Preserving Flow](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/von-neumann-mean-ergodic-theorem/measure-preserving-flow.md): the forcing flow $\omega$ preserving $\mu$.
- [Is Ergodic](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/von-neumann-mean-ergodic-theorem/is-ergodic.md): the ergodicity hypothesis on the forcing flow.

## Proof depends on

- [Kingman's subadditive ergodic theorem](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/kingman-s-subadditive-ergodic-theorem/kingman-ae-general.md): applied over the time-one map $\theta\mapsto\theta\cdot1$ to the subadditive sequence built from the lift, it gives the almost sure limit.

## Expansion

This page is not ready: its statement rests on T. Jäger (arXiv:0903.4664), and the setting, conditions (3.4), (3.5) and (3.6), and the theorem have not yet been compared with that work. A good expansion compares each of them with the cited version at the cited locators (Theorem 3.1 (Section 3)), keeps what the source states, corrects or removes what it does not, and records the version and locators used.

## Sources

- T. Jäger, "Neuronal coding of pacemaker neurons -- A random dynamical systems approach", *Communications on Pure and Applied Analysis* 10 (2011), 995–1009, <https://doi.org/10.3934/cpaa.2011.10.995>. Preprint version: arXiv:0903.4664 (2009), Theorem 3.1 (Section 3), <https://doi.org/10.48550/arXiv.0903.4664>.
