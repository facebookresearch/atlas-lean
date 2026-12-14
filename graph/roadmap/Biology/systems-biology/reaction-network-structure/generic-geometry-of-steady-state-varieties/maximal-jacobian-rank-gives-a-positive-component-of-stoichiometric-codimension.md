# Maximal Jacobian rank gives a positive component of stoichiometric codimension

Let $G$ be a mass-action reaction network with $n$ species, $m$ reactions and stoichiometric codimension $s^\ast$. Here $n,m$ are nonnegative integers and $0\le s^\ast\le n$. Write $r=n-s^\ast$, let $h(x,\kappa)$ be its mass-action vector field, and let $J(x,\kappa)=D_1h(x,\kappa)$ be its Jacobian with respect to $x$. Fix $\kappa^\ast\in\mathbb R^m_{>0}$ and $x^\ast\in\mathbb R^n_{>0}$ such that $h(x^\ast,\kappa^\ast)=0$ and $\operatorname{rank}J(x^\ast,\kappa^\ast)=r$. Define the real equilibrium variety by

$$
Z_{\kappa^\ast}=\lbrace x\in\mathbb R^n:h(x,\kappa^\ast)=0\rbrace.
$$

Equip $\mathbb R^n$ with the Zariski topology, whose closed sets are common zero loci of real polynomials, and $Z_{\kappa^\ast}$ with the induced topology. Define an irreducible component of $Z_{\kappa^\ast}$ to be a maximal nonempty irreducible closed subset of $Z_{\kappa^\ast}$ under inclusion. Here irreducible means that the subset cannot be expressed as the union of two proper subsets closed in its relative topology.

For a component $C$, define its vanishing ideal by $I(C)=\lbrace f\in\mathbb R[X_1,\ldots,X_n]:f(x)=0\text{ for all }x\in C\rbrace$ and its dimension as the Krull dimension of the coordinate ring $\mathbb R[X_1,\ldots,X_n]/I(C)$. The Krull dimension of a ring is the supremum of the lengths $d$ of strict chains $\mathfrak p_0\subsetneq\cdots\subsetneq\mathfrak p_d$ of prime ideals of that ring.

Some irreducible component of $Z_{\kappa^\ast}$ has dimension $s^\ast$ and intersects $\mathbb R^n_{>0}$.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- Cox, Little and O'Shea, section 9.6, Theorem 9, the tangent-space dimension theorem cited in the proof of Proposition 3.6(a).
- Section 2.1, systems (1) and (2) and Definition 2.2, for the stoichiometric constraints used in that application.

## Expansion

1. Prove the tangent-space dimension theorem (Cox, Little and O'Shea, section 9.6, Theorem 9) and its application to the equilibrium variety.

## Sources

- E. Feliu, S. Walcher and C. Wiuf, *Critical parameters for singular perturbation reductions of chemical reaction networks*, Journal of Nonlinear Science 32 (2022) 83, <https://doi.org/10.1007/s00332-022-09843-4>; Section 3.1, Proposition 3.6(a), proof of (a).
