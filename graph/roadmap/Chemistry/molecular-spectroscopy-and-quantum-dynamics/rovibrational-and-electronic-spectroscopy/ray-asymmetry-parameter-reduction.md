# Ray Asymmetry-Parameter Reduction and Reflection Theorem

The rigid asymmetric-top energies depend on the three rotational constants only through an affine rescaling of reduced energies that are functions of Ray's single asymmetry parameter, and these reduced energies are antisymmetric under reversing the sign of that parameter.

Let $A \ge B \ge C > 0$ with $A > C$ be rotational constants (energy units) about principal axes $a, b, c$, and let $H(A,B,C) = AJ_a^2 + BJ_b^2 + CJ_c^2$ act on the $(2J+1)$-dimensional space of total angular momentum $J$ (fixed laboratory projection). Define Ray's asymmetry parameter

$$
\kappa = \frac{2B - A - C}{A - C} \in [-1, 1].
$$

For $\kappa \in [-1,1]$ let $E^J_{-J}(\kappa) \le E^J_{-J+1}(\kappa) \le \cdots \le E^J_J(\kappa)$ be the eigenvalues, listed with multiplicity, of $\mathcal H(\kappa) = J_a^2 + \kappa J_b^2 - J_c^2$ on the same space, labeled by $\tau = -J, \dots, J$. Then the eigenvalues of $H(A,B,C)$, in increasing order, are

$$
E_\tau = \frac{A + C}{2}J(J+1) + \frac{A - C}{2}E^J_\tau(\kappa), \qquad \tau = -J, \dots, J,
$$

and the reduced energies satisfy the reflection identity

$$
E^J_\tau(-\kappa) = -E^J_{-\tau}(\kappa) \qquad \text{for all } \kappa \in [-1,1],\ \tau = -J,\dots,J.
$$

At the symmetric-top limits the reduced energies are $2K^2 - J(J+1)$ for $\kappa = -1$ (prolate) and $J(J+1) - 2K^2$ for $\kappa = +1$ (oblate), $K = 0, \dots, J$, each nonzero $K$ value occurring twice.

## Context

Ray's reduction collapses the three-parameter family of rigid rotors to a one-parameter family, which underlies the asymmetric-rotor correlation diagram connecting prolate and oblate limits and the classical tables of reduced energies.

## Depends on

None.

## Proof depends on

None.

## Expansion

The operator identity $H(A,B,C) = \tfrac{A+C}{2}\mathbf J^2 + \tfrac{A-C}{2}\mathcal H(\kappa)$ follows by comparing coefficients of $J_a^2, J_b^2, J_c^2$, and since $\mathbf J^2 = J(J+1)$ on the space and $\tfrac{A-C}{2} > 0$, ordering is preserved. For reflection, $\mathcal H(-\kappa) = -(J_c^2 + \kappa J_b^2 - J_a^2)$, and a rotation by $\pi/2$ about the $b$ axis is a unitary on the space mapping $J_a^2 \mapsto J_c^2$, $J_c^2 \mapsto J_a^2$ and fixing $J_b^2$, so $\mathcal H(-\kappa)$ is unitarily equivalent to $-\mathcal H(\kappa)$; negation reverses the order of eigenvalues. The limits use $J_b^2 + J_c^2 = \mathbf J^2 - J_a^2$ and its analogue. Prerequisites: unitary implementation of finite rotations on spin-$J$ representations, conjugation action on angular-momentum components, and order-reversal of spectra under negation.

## Sources

- B. S. Ray, Uber die Eigenwerte des asymmetrischen Kreisels, Z. Phys. 78, 74-91 (1932), [doi:10.1007/BF01342264](https://doi.org/10.1007/BF01342264)
