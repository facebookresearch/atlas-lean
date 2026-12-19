# Asymptotic Convergence of Well-Tempered Metadynamics

In the adiabatic mean-field limit of well-tempered metadynamics with bias factor $\gamma$, the bias converges, up to a growing additive constant, to $-(1-1/\gamma)F$, and the biased marginal of the collective variable converges to the density proportional to $e^{-\beta F/\gamma}$.

Let $(S,d)$ be a compact metric space with a finite Borel measure $\nu$, $\nu(S)>0$ (for example a torus with Lebesgue measure, or a finite set with counting measure), and let $F:S\to\mathbb{R}$ be continuous, the free energy of the collective variable. Let $T,\Delta T>0$, $\beta=1/(k_BT)$, $\gamma=(T+\Delta T)/T$ and $\omega>0$. In the limit where the collective variable equilibrates instantaneously under the current bias and the Gaussian kernel width tends to zero, the well-tempered bias $V(s,t)$ evolves by

$$
\partial_tV(s,t)=\omega\,e^{-V(s,t)/(k_B\Delta T)}\,\pi_t(s),\qquad \pi_t(s)=\frac{e^{-\beta(F(s)+V(s,t))}}{\int_Se^{-\beta(F+V(\cdot,t))}\,d\nu},
$$

with continuous initial bias $V(\cdot,0)$. Then this equation has a unique global solution in $C^1([0,\infty);C(S))$, and there is a function $c(t)$ with $c(t)=k_B\Delta T\log t+O(1)$ as $t\to\infty$ such that

$$
\sup_{s\in S}\left|V(s,t)-c(t)+\Big(1-\frac1\gamma\Big)F(s)\right|=O(t^{-\gamma}),\qquad \sup_{s\in S}\left|\pi_t(s)-\frac{e^{-\beta F(s)/\gamma}}{\int_Se^{-\beta F/\gamma}\,d\nu}\right|\to0 .
$$

## Context

Well-tempered metadynamics is one of the most widely used enhanced-sampling methods in molecular simulation; this result explains why the bias stops growing in shape and why the free energy can be read off as $F=-\gamma V/(\gamma-1)$ up to a constant.

## Depends on

None.

## Proof depends on

None.

## Expansion

Set $U=V+(1-1/\gamma)F$; using $\gamma/(T+\Delta T)=1/T$ one checks that $-V/(k_B\Delta T)-\beta(F+V)=-\gamma U/(k_B\Delta T)$, so $\partial_tU(s,t)=\omega e^{-\gamma U(s,t)/(k_B\Delta T)}/Z_t$ with $Z_t=\int_Se^{-\beta(F+V)}d\nu$ independent of $s$. Hence $e^{\gamma U(s,t)/(k_B\Delta T)}=e^{\gamma U(s,0)/(k_B\Delta T)}+\Phi(t)$ with a single scalar $\Phi$ solving $\Phi'=\gamma\omega/(k_B\Delta T Z_t)$, a locally Lipschitz scalar equation; since $V$ is nondecreasing in $t$, $Z_t\le Z_0$ and $\Phi$ grows at least linearly. Then $Z_t$ is comparable to $\Phi^{-(1-1/\gamma)}$, which gives $\Phi(t)\asymp t^\gamma$, and with $c(t)=(k_B\Delta T/\gamma)\log\Phi(t)$ the error equals $(k_B\Delta T/\gamma)\log\big(1+e^{\gamma U(s,0)/(k_B\Delta T)}/\Phi\big)=O(1/\Phi)$ uniformly. Uniqueness follows from local Lipschitz continuity of the right side on $C(S)$. The prerequisites are ordinary differential equations in the Banach space $C(S)$, comparison arguments for scalar equations, and uniform convergence of normalized exponentials.

## Sources

- J. F. Dama, M. Parrinello, G. A. Voth, Well-tempered metadynamics converges asymptotically, Phys. Rev. Lett. 112 (2014) 240602. [doi:10.1103/PhysRevLett.112.240602](https://doi.org/10.1103/PhysRevLett.112.240602)
- A. Barducci, G. Bussi, M. Parrinello, Well-tempered metadynamics: A smoothly converging and tunable free-energy method, Phys. Rev. Lett. 100 (2008) 020603. [doi:10.1103/PhysRevLett.100.020603](https://doi.org/10.1103/PhysRevLett.100.020603)
