# $\kappa$-variable mass-action system

Let $(\mathcal S,\mathcal C,\mathcal R)$ be a [chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md), where $\mathcal S$ is the finite species set, $\mathcal C$ the set of complexes and $\mathcal R$ the finite reaction set. Order the $d$ species and represent each complex $P$ by its coordinates $P_i$. For a concentration vector $c\in\mathbb R_{\geq0}^d$, write $c^P$ for its mass-action monomial $\prod_{i:P_i>0}c_i^{P_i}$, with value $1$ when the product is empty. Natural powers use $0^0=1$.

A $\kappa$-variable mass-action system is a quadruple $(\mathcal S,\mathcal C,\mathcal R,\kappa)$ with a piecewise differentiable rate-constant function

$$
\kappa:[0,\infty)\longrightarrow(\eta,1/\eta)^{\mathcal R}
$$

for some $0<\eta<1$. Here piecewise differentiability means that $\kappa$ is continuous on $[0,\infty)$ and, for every $T>0$, is differentiable outside finitely many points of $(0,T)$.

A concentration trajectory of this system from $c^0\in\mathbb R_{\geq0}^d$ is a function $c:[0,\infty)\to\mathbb R_{\geq0}^d$ satisfying $c(0)=c^0$ and, for every $t\geq0$,

$$
\dot c(t)=\sum_{P\to P'\in\mathcal R}\kappa_{P\to P'}(t)c(t)^P(P'-P).
$$

The derivative is taken within $[0,\infty)$, so it is a right derivative at $t=0$. Here $\kappa_{P\to P'}$ is the coordinate of $\kappa$ indexed by the reaction $P\to P'$, and $P'-P$ is its reaction vector. The initial condition may have zero coordinates. Empty species and reaction sets are allowed; when the reaction set is empty, its reaction sum is $0$. Only nonnegative times are considered.

## Sources

- G. Craciun, F. Nazarov and C. Pantea, *Persistence and permanence of mass-action and power-law dynamical systems*, SIAM J. Appl. Math. 73 (2013), 305–329, DOI [10.1137/100812355](https://doi.org/10.1137/100812355); arXiv copy <https://arxiv.org/abs/1010.3050>, Section 2.2, Definition 2.6 and equation (2.1), PDF p. 4.
