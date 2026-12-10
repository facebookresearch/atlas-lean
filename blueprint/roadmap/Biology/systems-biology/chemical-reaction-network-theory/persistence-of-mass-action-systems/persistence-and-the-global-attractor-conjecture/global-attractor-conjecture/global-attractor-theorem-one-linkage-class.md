# Global attractor theorem, one linkage class

This page is about the long-time behaviour of complex-balanced mass-action systems whose reaction graph is connected. It asks whether the unique positive equilibrium of a compatibility class attracts all trajectories that start in that class.

**Setting.** A chemical reaction network has species $S_1,\dots,S_N$, complexes $y\in\mathbb Z_{\ge0}^N$ and reactions $y_k\to y_k'$. Its *linkage classes* are the connected components of the reaction graph on complexes. Under mass-action kinetics with rate constants $\kappa_k>0$,

$$\dot x(t)=\sum_k\kappa_k\,x(t)^{y_k}\,(y_k'-y_k),\qquad x^{y}=\prod_ix_i^{y_i}.$$

Trajectories stay in the positive stoichiometric compatibility class $(x_0+S)\cap\mathbb R^N_{>0}$, where $S=\mathrm{span}\{y_k'-y_k\}$ and $\mathbb R^N_{>0}$ is the open positive orthant. A positive equilibrium $c\in\mathbb R^N_{>0}$ is *complex-balanced* if for every complex $y$, $\sum_{k:y_k=y}\kappa_kc^{y_k}=\sum_{k:y_k'=y}\kappa_kc^{y_k}$. A *complex-balanced* mass-action system is one that has such an equilibrium. Horn and Jackson showed that then every positive compatibility class contains exactly one positive equilibrium, which is complex-balanced and locally asymptotically stable relative to its compatibility class.

Write $\phi(t,x_0)$ for the solution with $\phi(0,x_0)=x_0$. An equilibrium $c$ *attracts* a trajectory if $\phi(t,x_0)\to c$ as $t\to\infty$.

**Theorem.** For a complex-balanced mass-action system whose reaction graph has one linkage class, the complex-balanced equilibrium in the interior of a positive compatibility class attracts every trajectory starting in that class.

## Depends on

- [Complex-balanced concentrations](../../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-complex-balanced.md)
- [Horn–Jackson: one equilibrium per compatibility class](../../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/exists-unique-equilibrium-of-is-complex.md)
- [Horn–Jackson](../../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-complex-balanced-of-mass-action-field.md)
- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)
- [Stoichiometric subspace](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [The pseudo-Helmholtz function does not increase along solutions](../../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/antitone-on-pseudo-helmholtz.md)
- [Equality in the Horn–Jackson inequality](../../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/helmholtz-rate-eq-zero-iff.md)
- [Single linkage class mass-action persistence](single-linkage-class-mass-action-persistence.md)

## Expansion

For complex-balanced systems the pseudo-Helmholtz free energy $\sum_ix_i(\log(x_i/c_i)-1)$ is a Lyapunov function, so trajectories are bounded and their $\omega$-limit sets consist of equilibria. So the only obstruction to global convergence is an $\omega$-limit point on the boundary. Persistence gives global attraction because the Lyapunov function leaves only the unique interior equilibrium as a possible limit.

## Sources

- David F. Anderson, "A Proof of the Global Attractor Conjecture in the Single Linkage Class Case", SIAM Journal on Applied Mathematics 71 (2011), 1487–1508, <https://doi.org/10.1137/11082631x>; numbering as in arXiv:1101.0761: Section 4.2 (corollary on the Global Attractor Conjecture for one linkage class).
