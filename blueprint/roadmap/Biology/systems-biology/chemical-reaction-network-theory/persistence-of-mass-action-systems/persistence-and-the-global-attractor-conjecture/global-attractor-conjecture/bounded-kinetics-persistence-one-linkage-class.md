# Bounded-kinetics persistence, one linkage class

This page asks whether species can die out along trajectories of a weakly reversible network with one linkage class when the rate constants are not fixed. Here they are positive functions of time, bounded above and away from zero.

**Setting.** A chemical reaction network has species $S_1,\dots,S_N$, complexes $y\in\mathbb Z_{\ge0}^N$ and reactions $y_k\to y_k'$. Its *linkage classes* are the connected components of the reaction graph on complexes, and it is *weakly reversible* if each linkage class is strongly connected. Under a kinetics with rate functions $R_k(x,t)$, the dynamics is

$$\dot x(t)=\sum_k R_k(x(t),t)\,(y_k'-y_k),\qquad x^{y}=\prod_ix_i^{y_i}.$$

The kinetics is *bounded mass-action* if $R_k(x,t)=\kappa_k(t)x^{y_k}$, where the functions $\kappa_k(t)$ satisfy $\eta<\kappa_k(t)<1/\eta$ for all $t\ge0$ and some fixed $\eta>0$.

$\mathbb R^N_{>0}$ is the open positive orthant, and $\partial\mathbb R^N_{\ge0}$ is the boundary of the non-negative orthant, that is, the non-negative points with at least one zero coordinate. $\phi(t,x_0)$ is the solution with $\phi(0,x_0)=x_0$, and $\phi_i(t,x_0)$ is its $i$th coordinate. Its $\omega$-limit set $\omega(\phi(\cdot,x_0))$ is the set of points $x\in\mathbb R^N$ such that $\phi(t_n,x_0)\to x$ for some sequence $t_n\to\infty$.

**Theorem.** Let the network be weakly reversible with a single linkage class, under *bounded* mass-action kinetics $R_k(x,t)=\kappa_k(t)x^{y_k}$ with $\eta<\kappa_k(t)<1/\eta$. If a trajectory $\phi(t,x_0)$ with $x_0\in\mathbb R^N_{>0}$ is bounded and its $\omega$-limit set lies either entirely in $\partial\mathbb R^N_{\ge0}$ or entirely in $\mathbb R^N_{>0}$, then $\omega(\phi(\cdot,x_0))\cap\partial\mathbb R^N_{\ge0}=\emptyset$, i.e. $\liminf_{t\to\infty}\phi_i(t,x_0)>0$ for all $i$.

## Depends on

- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

None.

## Expansion

Suppose a trajectory approaches a boundary point $z$. Along a subsequence, the monomials $x_n^{y}$ of the complexes can be partitioned into *tiers* of comparable growth. A key lemma then produces a non-negative conservation relation $w$, supported exactly on the species vanishing at $z$, that is constant across complexes in the same tier. Projecting the dynamics onto the vanishing species gives a lower-dimensional (reduced) network that is again weakly reversible with one linkage class, and the dominant tier pushes mass back into the interior, contradicting $x_n\to z$.

## Sources

- David F. Anderson, "A Proof of the Global Attractor Conjecture in the Single Linkage Class Case", SIAM Journal on Applied Mathematics 71 (2011), 1487–1508, <https://doi.org/10.1137/11082631x>; numbering as in arXiv:1101.0761: Section 4.2 (corollary to the proof of the main persistence theorem, for bounded mass-action kinetics).
