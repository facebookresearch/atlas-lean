# Stoichiometric compatibility classes are forward invariant

Let $(\mathcal S,\mathcal C,\mathcal R,\kappa)$ be a [$\kappa$-variable mass-action system](kappa-variable-mass-action-system.md) with $d$ ordered species and [stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md) $S\subseteq\mathbb R^d$, and let $c(t)$ be its concentration vector with initial condition $c(0)=c^0\in\mathbb R_{\geq0}^d$. Then $c(t)\in c^0+S$ and $c(t)\in\mathbb R_{\geq0}^d$ for all $t\geq0$. Hence the [stoichiometric compatibility class](stoichiometric-compatibility-class.md) $(c^0+S)\cap\mathbb R_{\geq0}^d$ is forward invariant for the system, and so is $(c^0+S)\cap\mathbb R_{>0}^d$.

## Depends on

- [$\kappa$-variable mass-action system](kappa-variable-mass-action-system.md)
- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Stoichiometric compatibility class](stoichiometric-compatibility-class.md)

## Proof depends on

- The source's paragraph after Definition 2.6: integration of equation (2.1), and the sign of the negative terms of $\dot c_i$ on the face $c_i=0$.

## Sources

G. Craciun, F. Nazarov and C. Pantea, *Persistence and permanence of mass-action and power-law dynamical systems*, SIAM J. Appl. Math. 73 (2013), 305–329, DOI [10.1137/100812355](https://doi.org/10.1137/100812355). Locators refer to the [arXiv copy](https://arxiv.org/abs/1010.3050).

Section 2.2, the paragraph after Definition 2.6, arXiv PDF p. 4:

> Note that integration of (2.1) yields $c(t) = c^0 + \sum_{P\to P'} \left(\int_{0}^t \kappa_{P\to P'}(s)c(s)^P ds\right) (P'-P)$, and therefore $c(t)\in c(0)+S$ for all times $t\geq 0.$ Moreover, it is easy to check that $c(t)\in \mathbb R^d_{\geq 0}$; indeed, all the negative terms in the expression of $\dot c_i(t)$ coming from the right hand side of (2.1) contain $c_i(t)$ as a factor and vanish on the face $c_i=0$ of $\mathbb R_{\ge 0}^d.$ We conclude that $(c^0+S)\cap \mathbb R_{\ge 0}^d$ is forward invariant for (2.1). Similarly one can notice that $(c^0+S)\cap \mathbb R_{>0}^d$ is also forward invariant for (2.1).
