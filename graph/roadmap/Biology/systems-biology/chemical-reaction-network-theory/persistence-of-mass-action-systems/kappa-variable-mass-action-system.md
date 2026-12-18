# Kappa-variable mass-action system

Let $n\ge 1$ be the number of species. Let $\mathcal C\subseteq\mathbb Z_{\ge 0}^n$ be a finite set of complexes and $\mathcal R$ a set of ordered pairs $P\to P'$ of distinct complexes, with every complex occurring in a reaction. A kappa-variable mass-action system on this network assigns a piecewise differentiable rate-constant function $\kappa:[0,\infty)\to(\eta,1/\eta)^{\mathcal R}$ for some $0<\eta<1$. At time $t$ and concentration $x\in\mathbb R_{\ge 0}^n$, the rate of $P\to P'$ is $\kappa_{P\to P'}(t)x^P$, where $x^P=\prod_{i=1}^n x_i^{P_i}$ and $0^0=1$. The concentration equation is

$$
\dot x(t)=\sum_{P\to P'\in\mathcal R}\kappa_{P\to P'}(t)x(t)^P(P'-P).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Pantea, On the persistence and global stability of mass-action systems, SIAM J. Math. Anal. 44 (2012), 1636–1673, arXiv:1103.0603v3, Definition 2.6 and equation (2.4).
