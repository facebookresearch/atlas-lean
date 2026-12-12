# Eckart Conditions and Existence of the Eckart Frame

For a nonlinear molecule, a molecule-fixed frame satisfying the Eckart conditions exists whenever the Eckart matrix has positive determinant, the frame is unique as the polar factor of that matrix, and in it rotation couples to vibration only through a term quadratic in the displacements.

Let $m_1, \dots, m_N > 0$ be nuclear masses and let $a_1, \dots, a_N \in \mathbb{R}^3$ be a reference configuration, not all on one line, with $\sum_i m_i a_i = 0$. Let $r_1, \dots, r_N \in \mathbb{R}^3$ be instantaneous laboratory-frame positions relative to the center of mass, so $\sum_i m_i r_i = 0$. For a rotation $C \in SO(3)$ write $\rho_i = C^{\mathsf T} r_i$ for the molecule-fixed coordinates. The Eckart rotational conditions are

$$
\sum_{i=1}^{N} m_i \, a_i \times (\rho_i - a_i) = 0 .
$$

Define the Eckart matrix $E = \sum_i m_i \, r_i a_i^{\mathsf T}$. The conditions hold for $C$ if and only if $C^{\mathsf T} E$ is a symmetric matrix. If $\det E > 0$, there is exactly one $C \in SO(3)$ for which $C^{\mathsf T} E$ is symmetric positive definite, namely the orthogonal polar factor

$$
C = E \, (E^{\mathsf T} E)^{-1/2},
$$

and this $C$ is also the unique minimizer over $SO(3)$ of $\sum_i m_i \lVert C^{\mathsf T} r_i - a_i \rVert^2$. On configurations with $\det E \le 0$ this characterization does not apply.

Along a smooth motion for which $\det E > 0$ throughout, let the frame rotate with angular velocity $\omega$ and write $d_i = \rho_i - a_i$. Then the laboratory kinetic energy is

$$
T = \tfrac12 \sum_i m_i \lVert \omega \times \rho_i \rVert^2 + \omega \cdot \sum_i m_i \, d_i \times \dot d_i + \tfrac12 \sum_i m_i \lVert \dot d_i \rVert^2 ,
$$

so the rotation-vibration (Coriolis) cross term is bilinear in the displacements and their velocities and contains no term linear in the displacements.

## Context

The Eckart frame gives the optimal separation of overall rotation from small-amplitude vibration and is the standard embedding behind normal-mode rovibrational Hamiltonians. Its polar-decomposition characterization makes the frame computable for any configuration away from the singular set.

## Depends on

None.

## Proof depends on

None.

## Expansion

Writing $u \times v$ through the antisymmetric part of $v u^{\mathsf T}$, the condition $\sum_i m_i a_i \times \rho_i = 0$ (the terms $a_i \times a_i$ vanish) is equivalent to symmetry of $\sum_i m_i \rho_i a_i^{\mathsf T} = C^{\mathsf T} E$. With a singular value decomposition $E = U \Sigma V^{\mathsf T}$, $\Sigma > 0$ and $\det(UV^{\mathsf T}) = 1$, maximizing $\operatorname{tr}(C^{\mathsf T}E) = \sum_k \sigma_k W_{kk}$ over $W = U^{\mathsf T} C V \in SO(3)$ forces $W = I$, which gives existence, uniqueness, and the minimization property. Differentiating the Eckart condition gives $\sum_i m_i a_i \times \dot d_i = 0$, which removes the linear part of the cross term $\omega \cdot \sum_i m_i \rho_i \times \dot\rho_i$. Prerequisites: polar decomposition and SVD for real $3\times3$ matrices, the trace-maximization (Kabsch) lemma, smoothness of the polar factor on $\det E > 0$, and the rotating-frame velocity decomposition.

## Sources

- C. Eckart, Some Studies Concerning Rotating Axes and Polyatomic Molecules, Phys. Rev. 47, 552-558 (1935), [doi:10.1103/PhysRev.47.552](https://doi.org/10.1103/PhysRev.47.552)
