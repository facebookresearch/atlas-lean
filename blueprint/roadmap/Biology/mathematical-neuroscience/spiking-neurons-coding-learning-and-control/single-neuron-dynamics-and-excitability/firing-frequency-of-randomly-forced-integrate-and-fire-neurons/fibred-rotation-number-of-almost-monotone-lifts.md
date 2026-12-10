# Fibred rotation number of almost-monotone lifts

This page concerns random dynamical systems on the real line that lift randomly forced circle flows over an ergodic base flow, where the flows may be discontinuous and only almost monotone. It asks when the fibred rotation number, the mean speed of the lifted angle, exists and does not depend on the fibre or on the starting point.

**Setting.** Let $(\Theta,\mathcal B,\mu)$ be a probability space with a flow $\omega$ that preserves $\mu$, written $\theta\mapsto\theta\cdot t$. Let $\Psi(t,\theta,x)=(\theta\cdot t,\psi_t(\theta,x))$ be a measurable random dynamical system on $\Theta\times\mathbb R$, not necessarily continuous, with the cocycle property $\psi_{t_1+t_2}(\theta,x)=\psi_{t_2}(\theta\cdot t_1,\psi_{t_1}(\theta,x))$. Consider the conditions (3.4) $\psi_t(\theta,x+1)=\psi_t(\theta,x)+1$ for all $t,\theta,x$, so that $\Psi$ lifts a randomly forced circle flow; (3.5) there is $C\ge0$ with $\psi_t(\theta,x)\le\psi_t(\theta,x')+C$ for all $t,\theta$ and $x\le x'$ (almost monotonicity); and (3.6) there is $\eta\ge0$ with $|\psi_t(\theta,x)-x|\le\eta$ for all $t\in[0,1]$, $\theta\in\Theta$ and $x\in\mathbb R$.

**Theorem.** Suppose $(\Theta,\mathcal B,\mu,\omega)$ is ergodic and $\Psi$ satisfies (3.4), (3.5) and (3.6). Then there are $\rho\in\mathbb R$ and a set $\Theta_0$ of full measure with $\lim_{t\to\infty}(\psi_t(\theta,x)-x)/t=\rho$ for all $(\theta,x)\in\Theta_0\times\mathbb R$.

**Remark.** The bound (3.6) cannot be dropped: on $\Theta=\mathbb R/\mathbb Z$ with Lebesgue measure and $\theta\cdot t=\theta+t$, let $g(\theta)=1/\operatorname{dist}(\theta,\mathbb Z)$ for $\theta\notin\mathbb Z$ and $g=0$ on $\mathbb Z$; then $\psi_t(\theta,x)=x+g(\theta+t)-g(\theta)$ satisfies the cocycle property, (3.4) and (3.5) with $C=0$, but $(\psi_t(\theta,x)-x)/t$ is unbounded as $t\to\infty$ along times with $\theta+t$ close to $\mathbb Z$ and tends to $0$ along $\theta+t\in\tfrac12+\mathbb Z$, so it has no limit for any $\theta$. (The source's quantifier in (3.5) prints a stray circle factor, $\mathbb T\,\mathbb T^1\,\Theta\times\mathbb R^2$; the range meant is all $t$, $\theta$ and $x\le x'$.)

## Sources

- T. Jäger, "Neuronal coding of pacemaker neurons -- A random dynamical systems approach", *Communications on Pure and Applied Analysis* 10 (2011), 995–1009, <https://doi.org/10.3934/cpaa.2011.10.995>. Preprint version: arXiv:0903.4664 (2009), Theorem 3.1 (Section 3), <https://doi.org/10.48550/arXiv.0903.4664>.
