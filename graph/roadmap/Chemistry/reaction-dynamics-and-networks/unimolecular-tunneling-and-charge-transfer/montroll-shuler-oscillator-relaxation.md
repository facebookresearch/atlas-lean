# Montroll–Shuler Harmonic-Oscillator Relaxation Theorem

For harmonic oscillators relaxing in a heat bath with Landau–Teller ladder transition rates, the mean vibrational quantum number relaxes exactly exponentially at rate $\kappa(1-e^{-\theta})$ from any initial distribution, and Boltzmann distributions stay Boltzmann (canonical invariance).

Let $x_n(t)\ge 0$, $n\in\mathbb{Z}_{\ge 0}$, be the fraction of oscillators in level $n$, with $\sum_n x_n(t)=1$. Let $\kappa>0$ be the collision rate times the $1\to 0$ transition probability, and let $\theta=h\nu/(k_BT)>0$ with $\nu$ the oscillator frequency and $T$ the bath temperature. With downward rates $\kappa n$ from level $n$ and upward rates $\kappa(n+1)e^{-\theta}$ (detailed balance), the master equation is

$$
\dot x_n=\kappa\big[(n+1)x_{n+1}-\big(n+(n+1)e^{-\theta}\big)x_n+ne^{-\theta}x_{n-1}\big],\qquad x_{-1}\equiv 0 .
$$

Assume the initial mean $\langle n\rangle_0=\sum_n n\,x_n(0)$ is finite.

**Statement.**

1. The generating function $G(s,t)=\sum_n x_n(t)s^n$, $|s|\le 1$, satisfies the first-order linear equation $\partial_tG=\kappa(1-s)\big[(1-e^{-\theta}s)\,\partial_sG-e^{-\theta}G\big]$, whose solution by characteristics is unique among probability generating functions with finite mean and gives $x_n(t)$ in closed form.
2. The mean quantum number satisfies $\langle n\rangle(t)=\langle n\rangle_{\mathrm{eq}}+\big(\langle n\rangle_0-\langle n\rangle_{\mathrm{eq}}\big)e^{-\kappa(1-e^{-\theta})t}$, where $\langle n\rangle_{\mathrm{eq}}=e^{-\theta}/(1-e^{-\theta})$; the relaxation rate does not depend on the initial distribution.
3. Canonical invariance: if $x_n(0)=(1-z_0)z_0^{\,n}$ with $0\le z_0<1$, then $x_n(t)=(1-z(t))z(t)^n$ for all $t\ge 0$, where $z$ solves $\dot z=-\kappa(1-z)(z-e^{-\theta})$ with $z(0)=z_0$. The vibrational temperature $T_v(t)$ defined by $z(t)=e^{-h\nu/(k_BT_v(t))}$ (with $T_v=0$ when $z=0$) is monotone in $t$ and converges to $T$ as $t\to\infty$.

## Context

The Montroll–Shuler model is the exactly solvable prototype of collisional vibrational relaxation and of the master-equation approach to energy transfer in unimolecular kinetics. Its single relaxation rate underlies the Landau–Teller relaxation-time law.

## Depends on

None.

## Proof depends on

None.

## Expansion

Multiplying the master equation by $s^n$ and summing gives the generating-function equation; evaluating $\partial_sG$ at $s=1$ gives the closed linear equation $d\langle n\rangle/dt=-\kappa(1-e^{-\theta})\langle n\rangle+\kappa e^{-\theta}$, which integrates to item 2. Substituting the geometric ansatz $G=(1-z)/(1-zs)$ reduces the partial differential equation to the Riccati equation for $z$, whose solutions stay on one side of the fixed point $e^{-\theta}$ and converge to it monotonically, giving item 3. Prerequisites are well-posedness of the infinite linear system in the space of probability sequences with finite first moment, the justification of differentiating the generating function termwise, and the method of characteristics for the resulting first-order equation.

## Sources

- [E. W. Montroll and K. E. Shuler, Studies in nonequilibrium rate processes. I. The relaxation of a system of harmonic oscillators, J. Chem. Phys. 26 (1957) 454–464](https://doi.org/10.1063/1.1743326)
