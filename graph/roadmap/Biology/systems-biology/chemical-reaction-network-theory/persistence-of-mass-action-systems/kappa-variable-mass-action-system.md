# $\kappa$-variable mass-action system

Let $(\mathcal S,\mathcal C,\mathcal R)$ be a [chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md), where $\mathcal S$ is the species set, $\mathcal C$ the set of complexes and $\mathcal R$ the reaction set. Order the $d$ species and represent each complex $P$ by its coordinates $P_i$. For a concentration vector $c\in\mathbb R_{\geq0}^d$, write $c^P$ for its mass-action monomial $\prod_{i:P_i>0}c_i^{P_i}$, with value $1$ when the product is empty.

A $\kappa$-variable mass-action system is a quadruple $(\mathcal S,\mathcal C,\mathcal R,\kappa)$ with a piecewise differentiable rate-constant function

$$
\kappa:[0,\infty)\longrightarrow(\eta,1/\eta)^{\mathcal R}
$$

for some $0<\eta<1$. Its concentration vector with initial condition $c(0)=c^0\in\mathbb R_{\geq0}^d$ satisfies

$$
\dot c(t)=\sum_{P\to P'\in\mathcal R}\kappa_{P\to P'}(t)c(t)^P(P'-P).
$$

Here $\kappa_{P\to P'}$ is the coordinate of $\kappa$ indexed by the reaction $P\to P'$, and $P'-P$ is its reaction vector. Thus $\dot c(t)=f_{\kappa(t)}(c(t))$, where $f_k$ is the [mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md) with rate constants $k$. The initial condition may have zero coordinates. The definition also includes an empty reaction set; its reaction sum is then $0$.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Sources

G. Craciun, F. Nazarov and C. Pantea, *Persistence and permanence of mass-action and power-law dynamical systems*, SIAM J. Appl. Math. 73 (2013), 305–329, DOI [10.1137/100812355](https://doi.org/10.1137/100812355). Locators refer to the [arXiv copy](https://arxiv.org/abs/1010.3050).

Section 2.2, Definition 2.6 and equation (2.1), PDF p. 4:

> A $\kappa$-variable mass-action system is a quadruple $({\cal S}, {\cal C}, {\cal R}, \kappa)$ where $({\cal S}, {\cal C}, {\cal R})$ is a reaction network and $\kappa:\mathbb R_{\geq 0}\to (\eta, 1/\eta)^{\cal R}$ for some $\eta < 1$ is a piecewise differentiable function called the rate constants function.
