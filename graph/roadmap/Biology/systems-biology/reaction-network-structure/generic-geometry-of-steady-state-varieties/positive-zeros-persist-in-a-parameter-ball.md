# Positive zeros persist in a parameter ball

Let $G$ be a mass-action [reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md) with $n$ species, $m$ reactions and [stoichiometric codimension](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md) $s^\ast$. Here $n,m$ are nonnegative integers and $0\le s^\ast\le n$. Write $r=n-s^\ast$, let $h(x,\kappa)$ be its [mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md), and let $J(x,\kappa)=D_1h(x,\kappa)$ be its Jacobian with respect to $x$. Fix $\kappa^\ast\in\mathbb R^m_{>0}$ and $x^\ast\in\mathbb R^n_{>0}$ such that $h(x^\ast,\kappa^\ast)=0$ and $\operatorname{rank}J(x^\ast,\kappa^\ast)=r$. Let $U\subseteq\mathbb R^{n+m}_{>0}$ be an open Euclidean ball containing $(x^\ast,\kappa^\ast)$, and let

$$
\widehat U=\lbrace\kappa\in\mathbb R^m_{>0}:(x,\kappa)\in U\text{ for some }x\in\mathbb R^n_{>0}\rbrace
$$

be its projection onto the rate-constant variables. There is an open Euclidean ball $B$ centered at $\kappa^\ast$, with $B\subseteq\widehat U$, such that for every $\kappa\in B$ there exists $x\in\mathbb R^n_{>0}$ with $h(x,\kappa)=0$.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

1. Prove the statement when $r=0$ or $m=0$.

## Sources

- E. Feliu, S. Walcher and C. Wiuf, *Critical parameters for singular perturbation reductions of chemical reaction networks*, Journal of Nonlinear Science 32 (2022) 83, <https://doi.org/10.1007/s00332-022-09843-4>; Section 3.1, Proposition 3.6(a), proof of (a).
