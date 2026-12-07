# Uniform persistence gives permanence

This page concerns connected, weakly reversible mass action systems with rate constants that stay between two fixed positive bounds, on one positive stoichiometric compatibility class. It asks what a uniform lower bound on the eventual species concentrations over that class gives for all trajectories in the class.

**Setting.** A mass action system $\{\mathscr{S},\mathscr{C},\mathscr{R},\mathscr{K}(t)\}$ with species $S_1,\dots,S_N$ has a finite set $\mathscr{C}$ of complexes $y\in\mathbb{Z}^N_{\ge0}$, a finite set $\mathscr{R}$ of reactions $y\to y'$ between complexes, and rate functions $\kappa_{y\to y'}(t)>0$. Here $\mathbb{R}^N_{>0}$ is the set of vectors in $\mathbb{R}^N$ with all coordinates positive. For $x\in\mathbb{R}^N_{>0}$ and a complex $y$, we write $x^{y}=x_1^{y_1}\cdots x_N^{y_N}$. The trajectory $\phi(t)=\phi(t,x_0)$ with initial point $x_0$ evolves by

$$\dot\phi(t)=\sum_{y\to y'\in\mathscr{R}}\kappa_{y\to y'}(t)\,\phi(t)^{y}\,(y'-y),\qquad \phi(0)=x_0\in\mathbb{R}^N_{>0},$$

and $\phi_i(t,x_0)$ is its $i$-th coordinate, the concentration of $S_i$. The *reaction graph* has the complexes as nodes and a directed edge from $y$ to $y'$ for each reaction $y\to y'\in\mathscr{R}$. The system is *weakly reversible* if every reaction lies on a directed cycle of the reaction graph. It has a *single linkage class* if the reaction graph is connected. It has *bounded kinetics* if there is $\eta>0$ with $\eta<\kappa_{y\to y'}(t)<1/\eta$ for all reactions and all $t$ (the non-autonomous case includes constant rates).

The *stoichiometric subspace* $S$ is the span of the reaction vectors $y'-y$, $y\to y'\in\mathscr{R}$. A *positive stoichiometric compatibility class* is a set $P=(z+S)\cap\mathbb{R}^N_{>0}$ for some $z\in\mathbb{R}^N_{>0}$, where $z+S=\{z+v: v\in S\}$. For a real function $f$ of $t\ge0$, $\liminf_t f(t)=\lim_{T\to\infty}\inf_{t\ge T}f(t)$ and $\limsup_t f(t)=\lim_{T\to\infty}\sup_{t\ge T}f(t)$ are its limit inferior and limit superior as $t\to\infty$.

**Theorem.** Let the system be a single-linkage-class, weakly reversible, non-autonomous mass action system with bounded kinetics. If, on a positive stoichiometric compatibility class $P$, there is $\delta>0$ with $\liminf_t\phi_i(t,x_0)>\delta$ for all $i$ and all $x_0\in P$, then there is $\rho>0$ with $\rho<\liminf_t\phi_i(t,x_0)\le\limsup_t\phi_i(t,x_0)<1/\rho$ for all $i$ and $x_0\in P$.

## Depends on

- [Weak reversibility is equivalent to strongly connected linkage classes](../../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-weakly-reversible-iff-reachable.md)
- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

- [Boundedness for single linkage class networks](boundedness-for-single-linkage-class-networks.md)
- [Tier lemma for partially monotonic sequences](tier-lemma-for-partially-monotonic-sequences.md)

## Expansion

The permanence corollary follows by compactness once both persistence and boundedness hold uniformly on $P$.

## Sources

- David F. Anderson, "Boundedness of trajectories for weakly reversible, single linkage class reaction systems", Journal of Mathematical Chemistry 49 (2011), 2275–2290, <https://doi.org/10.1007/s10910-011-9886-4>; numbering as in arXiv:1104.4992: Corollary 3.15.
