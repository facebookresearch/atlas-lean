# A positive equilibrium has a local good neighbourhood

Let $G$ be a mass-action [reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md) with $n$ species, $m$ reactions and [stoichiometric codimension](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md) $s^\ast$. Here $n,m$ are nonnegative integers and $0\le s^\ast\le n$. Write $r=n-s^\ast$, let $h(x,\kappa)$ be its [mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md), and let $J(x,\kappa)=D_1h(x,\kappa)$ be its Jacobian with respect to $x$. Fix $\kappa^\ast\in\mathbb R^m_{>0}$ and $x^\ast\in\mathbb R^n_{>0}$ such that $h(x^\ast,\kappa^\ast)=0$ and $\operatorname{rank}J(x^\ast,\kappa^\ast)=r$. Let $V_{\mathrm{rank}}$ be the [deficient-Jacobian equilibrium locus](deficient-jacobian-equilibrium-locus.md) and $V_{\mathrm H}$ the [vanishing-Hurwitz-determinant equilibrium locus](vanishing-hurwitz-determinant-equilibrium-locus.md). Let $\Delta_1(x,\kappa),\ldots,\Delta_r(x,\kappa)$ be the [Hurwitz determinants](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/linear-multistep-methods/absolute-stability-and-a-stability/routh-hurwitz-criterion.md) of $\det(\tau I_n-J(x,\kappa))/\tau^{s^\ast}$, where $\tau$ is the polynomial indeterminate and $I_n$ is the identity matrix.

There is an open Euclidean ball $U$ containing $(x^\ast,\kappa^\ast)$ and contained in $\mathbb R^{n+m}_{>0}\setminus V_{\mathrm{rank}}$, such that its nonempty intersection with the zero set of $h$ consists of points $(x,\kappa)$ with $\operatorname{rank}J(x,\kappa)=r$. If, additionally, $J(x^\ast,\kappa^\ast)$ has $r$ eigenvalues with negative real part, $U$ can instead be chosen in $\mathbb R^{n+m}_{>0}\setminus V_{\mathrm H}$ so that every equilibrium in $U$ has rank $r$ and $\Delta_j(x,\kappa)>0$ for every $1\le j\le r$.

In the respective case, the projection of $U$ onto $\mathbb R^m_{>0}$ contains a nonempty open Euclidean ball $B_0$ such that every $\kappa_0\in B_0$ admits $x_0\in\mathbb R^n_{>0}$ with $h(x_0,\kappa_0)=0$ and rank $r$, respectively additionally $r$ eigenvalues with negative real part.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Hurwitz determinants for the reduced mass-action characteristic polynomial](hurwitz-determinants-for-the-reduced-mass-action-characteristic-polynomial.md)
- [Routh–Hurwitz criterion](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/linear-multistep-methods/absolute-stability-and-a-stability/routh-hurwitz-criterion.md)
- [Deficient-Jacobian equilibrium locus](deficient-jacobian-equilibrium-locus.md)
- [Vanishing-Hurwitz-determinant equilibrium locus](vanishing-hurwitz-determinant-equilibrium-locus.md)

## Proof depends on

- [Exceptional equilibrium loci are real algebraic](exceptional-equilibrium-loci-are-real-algebraic.md)
- [Hurwitz determinants for the reduced mass-action characteristic polynomial](hurwitz-determinants-for-the-reduced-mass-action-characteristic-polynomial.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Expansion

- Prove that $\operatorname{rank}J(x,\kappa)\le r$ for all $(x,\kappa)\in\mathbb R^n_{>0}\times\mathbb R^m_{>0}$ (Feliu–Walcher–Wiuf 2022, Section 2.1).
- Prove that the Hurwitz determinants are positive on the chosen ball (used without proof in Feliu–Walcher–Wiuf 2022, Section 3.1, proof of Proposition 3.6(a)).
- Prove that the projected equilibria lie inside $U$ (used without proof in Feliu–Walcher–Wiuf 2022, Section 3.1, proof of Proposition 3.6(a)).

## Sources

- E. Feliu, S. Walcher and C. Wiuf, *Critical parameters for singular perturbation reductions of chemical reaction networks*, Journal of Nonlinear Science 32 (2022) 83, <https://doi.org/10.1007/s00332-022-09843-4>; Section 3.1, Proposition 3.6(a), proof of (a).
