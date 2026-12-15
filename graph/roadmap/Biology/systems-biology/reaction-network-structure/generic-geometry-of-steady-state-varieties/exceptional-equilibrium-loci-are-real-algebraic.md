# Exceptional equilibrium loci are real algebraic

Let $G$ be a mass-action [reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md) with $n$ species, $m$ reactions and [stoichiometric codimension](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md) $s^\ast$, where $n,m$ are nonnegative integers and $0\le s^\ast\le n$. Let $V_{\mathrm{rank}}$ be its [deficient-Jacobian equilibrium locus](deficient-jacobian-equilibrium-locus.md) and $V_{\mathrm H}$ its [vanishing-Hurwitz-determinant equilibrium locus](vanishing-hurwitz-determinant-equilibrium-locus.md).

Each of $V_{\mathrm{rank}}$ and $V_{\mathrm H}$ is a real algebraic subset of $\mathbb R^{n+m}$, meaning a common zero set of real polynomials.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Deficient-Jacobian equilibrium locus](deficient-jacobian-equilibrium-locus.md)
- [Vanishing-Hurwitz-determinant equilibrium locus](vanishing-hurwitz-determinant-equilibrium-locus.md)
- [Hurwitz determinants for the reduced mass-action characteristic polynomial](hurwitz-determinants-for-the-reduced-mass-action-characteristic-polynomial.md)

## Proof depends on

None.

## Expansion

- Prove that $\det(\tau I_n-J(x,\kappa))=\tau^{s^\ast}q_{x,\kappa}(\tau)$ for a monic polynomial $q_{x,\kappa}$ of degree $n-s^\ast$ in $\tau$ whose coefficients are real polynomials in $(x,\kappa)$ (used without proof in Feliu–Walcher–Wiuf 2022, Section 3.1, proof of Proposition 3.6(a)).
- Prove that $V_{\mathrm{rank}}$ is the common zero set of the coordinates of $h$ and of all $(n-s^\ast)\times(n-s^\ast)$ minors of $J$ (not covered in Feliu–Walcher–Wiuf 2022, Section 3.1, proof of Proposition 3.6(a)).
- Prove that $V_{\mathrm H}$ is the common zero set of the coordinates of $h$ and of the product of the Hurwitz determinants of $q_{x,\kappa}$, a real polynomial in $(x,\kappa)$ (not covered in Feliu–Walcher–Wiuf 2022, Section 3.1, proof of Proposition 3.6(a)).

## Sources

- E. Feliu, S. Walcher and C. Wiuf, *Critical parameters for singular perturbation reductions of chemical reaction networks*, Journal of Nonlinear Science 32 (2022) 83, <https://doi.org/10.1007/s00332-022-09843-4>; Section 3.1, Proposition 3.6(a), proof of (a).
