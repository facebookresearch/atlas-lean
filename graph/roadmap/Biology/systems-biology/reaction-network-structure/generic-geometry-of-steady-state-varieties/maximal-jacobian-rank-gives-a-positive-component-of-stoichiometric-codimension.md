# Maximal Jacobian rank gives a positive component of stoichiometric codimension

Let $G$ be a mass-action [reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md) with $n$ species, $m$ reactions and [stoichiometric codimension](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md) $s^\ast$. Here $n,m$ are nonnegative integers and $0\le s^\ast\le n$. Write $r=n-s^\ast$, let $h(x,\kappa)$ be its [mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md), and let $J(x,\kappa)=D_1h(x,\kappa)$ be its Jacobian with respect to $x$. Fix $\kappa^\ast\in\mathbb R^m_{>0}$ and $x^\ast\in\mathbb R^n_{>0}$ such that $h(x^\ast,\kappa^\ast)=0$ and $\operatorname{rank}J(x^\ast,\kappa^\ast)=r$. Define the real equilibrium variety by

$$
Z_{\kappa^\ast}=\lbrace x\in\mathbb R^n:h(x,\kappa^\ast)=0\rbrace.
$$

Equip $\mathbb R^n$ with the Zariski topology, whose [closed sets](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md) are common zero loci of real polynomials, and $Z_{\kappa^\ast}$ with the induced topology. Define an irreducible component of $Z_{\kappa^\ast}$ to be a maximal nonempty irreducible closed subset of $Z_{\kappa^\ast}$ under inclusion. Here irreducible means that the subset cannot be expressed as the union of two proper subsets closed in its relative topology.

For a component $C$, define its vanishing [ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md) by $I(C)=\lbrace f\in\mathbb R[X_1,\ldots,X_n]:f(x)=0\text{ for all }x\in C\rbrace$ and its dimension as the [Krull dimension](../../../../RingTheory/local-rings/krull-dimension/krull-dimension.md) of the coordinate ring $\mathbb R[X_1,\ldots,X_n]/I(C)$.

Some irreducible component of $Z_{\kappa^\ast}$ has dimension $s^\ast$ and intersects $\mathbb R^n_{>0}$.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

None.

## Expansion

- Prove that some irreducible component of $Z_{\kappa^\ast}$ has dimension $s^\ast$ and contains $x^\ast$ (used without proof in Feliu–Walcher–Wiuf 2022, Section 3.1, proof of Proposition 3.6(a), citing Cox, Little and O'Shea, Section 9.6, Theorem 9).

## Sources

- E. Feliu, S. Walcher and C. Wiuf, *Critical parameters for singular perturbation reductions of chemical reaction networks*, Journal of Nonlinear Science 32 (2022) 83, <https://doi.org/10.1007/s00332-022-09843-4>; Section 3.1, Proposition 3.6(a), proof of (a).
