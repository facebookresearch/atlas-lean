# Hurwitz determinants for the reduced mass-action characteristic polynomial

Let $G$ be a mass-action [reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md) with $n$ species, $m$ reactions and [stoichiometric codimension](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md) $s^\ast$. Here $n,m$ are nonnegative integers and $0\le s^\ast\le n$. Write $r=n-s^\ast$, let $h(x,\kappa)$ be its [mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md), and let $J(x,\kappa)=D_1h(x,\kappa)$ be its Jacobian with respect to $x$. Fix $\kappa^\ast\in\mathbb R^m_{>0}$ and $x^\ast\in\mathbb R^n_{>0}$ with $h(x^\ast,\kappa^\ast)=0$ and $\operatorname{rank}J(x^\ast,\kappa^\ast)=r$. Let $\tau$ be the polynomial indeterminate, let $I_n$ be the $n$ by $n$ identity matrix, and write

$$
q(\tau)=\frac{\det(\tau I_n-J(x^\ast,\kappa^\ast))}{\tau^{s^\ast}}.
$$

Let $\Delta_1,\ldots,\Delta_r$ be the [Hurwitz determinants](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/linear-multistep-methods/absolute-stability-and-a-stability/routh-hurwitz-criterion.md) of this degree-$r$ polynomial. Then $J(x^\ast,\kappa^\ast)$ has $r$ eigenvalues with negative real part if and only if $\Delta_j>0$ for every $1\le j\le r$. Eigenvalues are counted with algebraic multiplicity.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Routh–Hurwitz criterion](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/linear-multistep-methods/absolute-stability-and-a-stability/routh-hurwitz-criterion.md)

## Proof depends on

- [Routh–Hurwitz criterion](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/linear-multistep-methods/absolute-stability-and-a-stability/routh-hurwitz-criterion.md)

## Expansion

- Prove that $\tau^{s^\ast}$ divides $\det(\tau I_n-J(x^\ast,\kappa^\ast))$ (used without proof in Feliu–Walcher–Wiuf 2022, Section 3.1, proof of Proposition 3.6(a)).

## Sources

- E. Feliu, S. Walcher and C. Wiuf, *Critical parameters for singular perturbation reductions of chemical reaction networks*, Journal of Nonlinear Science 32 (2022) 83, <https://doi.org/10.1007/s00332-022-09843-4>; Section 3.1, Proposition 3.6(a), proof of (a).
