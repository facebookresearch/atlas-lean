# Deficient-Jacobian equilibrium locus

Let $G$ be a mass-action [reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md) with $n$ species, $m$ reactions and [stoichiometric codimension](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md) $s^\ast$. Here $n,m$ are nonnegative integers and $0\le s^\ast\le n$. Write $r=n-s^\ast$, let $h(x,\kappa)$ be its [mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md), and let $J(x,\kappa)=D_1h(x,\kappa)$ be its Jacobian with respect to $x$. In the real variables $(x,\kappa)\in\mathbb R^{n+m}$, define the deficient-Jacobian equilibrium locus by

$$
V_{\mathrm{rank}}=\lbrace(x,\kappa)\in\mathbb R^{n+m}:h(x,\kappa)=0, \operatorname{rank}J(x,\kappa)<r\rbrace.
$$

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

None.

## Sources

- E. Feliu, S. Walcher and C. Wiuf, *Critical parameters for singular perturbation reductions of chemical reaction networks*, Journal of Nonlinear Science 32 (2022) 83, <https://doi.org/10.1007/s00332-022-09843-4>; Section 3.1, Proposition 3.6(a), proof of (a).
