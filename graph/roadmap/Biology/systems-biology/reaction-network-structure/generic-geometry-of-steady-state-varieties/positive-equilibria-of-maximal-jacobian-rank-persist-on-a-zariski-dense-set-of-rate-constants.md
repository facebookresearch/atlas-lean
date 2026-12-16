# Positive equilibria of maximal Jacobian rank persist on a Zariski-dense set of rate constants

If a mass-action system has, for one vector of positive rate constants, a positive equilibrium whose Jacobian has rank $n - s^*$, the largest rank allowed by the conservation laws, then the same holds for all rate constants near it, and hence for a Zariski-dense set of positive rate constants. The source states the condition as this rank condition and does not call such equilibria nondegenerate.

**Setting.** Let $G$ be a [chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md) with $n$ species and $m$ reactions, whose [stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md) has codimension $s^*$ in $\mathbb{R}^n$. For $\kappa \in \mathbb{R}^m_{\ge 0}$ let $h(x, \kappa)$ be the right-hand side of the [mass-action system](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md) $\dot x = h(x, \kappa)$, let $V(h(\cdot, \kappa)) = \{x \in \mathbb{R}^n : h(x, \kappa) = 0\}$, and let $D_1h$ denote the Jacobian matrix with respect to $x$.

**Statement.** Let $\kappa^* \in \mathbb{R}^m_{>0}$ and suppose some $x^* \in \mathbb{R}^n_{>0} \cap V(h(\cdot, \kappa^*))$ has $\operatorname{rank} D_1h(x^*, \kappa^*) = n - s^*$ (respectively, additionally, $D_1h(x^*, \kappa^*)$ has $n - s^*$ eigenvalues with negative real part). Then the same holds, with some positive zero of $h(\cdot, \kappa)$, for every $\kappa$ in a norm-open neighbourhood of $\kappa^*$, and therefore for a Zariski-dense subset of $\mathbb{R}^m_{>0}$ containing $\kappa^*$. In particular, some irreducible component of $V(h(\cdot, \kappa^*))$ has dimension $s^*$ and meets the positive orthant.

## Depends on

- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Expansion

*Proof in the source.* Proposition 3.6(a) uses the implicit function theorem to obtain a norm-open parameter neighbourhood, which is Zariski dense. Its eigenvalue clause uses the Hurwitz-determinant criterion, and its dimension clause uses the tangent-space dimension theorem cited there to Cox, Little and O'Shea, §9.6, Theorem 9.

*Proof prerequisites.* The Hurwitz-determinant criterion for the number of eigenvalues with negative real part; the Zariski density of Euclidean balls in $\mathbb{R}^m$; the tangent-space dimension theorem for varieties. Part (b) of the proposition, on Tikhonov–Fenichel parameter values, is not stated here.

## Sources

- E. Feliu, S. Walcher and C. Wiuf, *Critical parameters for singular perturbation reductions of chemical reaction networks*, Journal of Nonlinear Science 32 (2022) 83, <https://doi.org/10.1007/s00332-022-09843-4>; published version, Definition 2.2 (stoichiometric subspace, dimension and codimension of a network), system (2), and Proposition 3.6(a) with its proof.
