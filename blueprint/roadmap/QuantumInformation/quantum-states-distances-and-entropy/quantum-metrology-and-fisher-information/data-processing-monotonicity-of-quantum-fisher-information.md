# Data-processing monotonicity of quantum Fisher information

Applying any parameter-independent quantum channel $\Phi$ to a smooth state family $\rho_\theta$ cannot increase the quantum Fisher information: $F_Q(\Phi(\rho_\theta)) \le F_Q(\rho_\theta)$, with equality whenever $\Phi$ is an isometric channel.

Let $\Phi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ be a $\theta$-independent quantum channel between finite-dimensional complex Hilbert spaces of positive dimensions, and let $\rho_\theta$ be a $C^1$ one-parameter family of density operators on $\mathcal{H}_A$ ($\theta \in I$). Then $\sigma_\theta = \Phi(\rho_\theta)$ satisfies

$$
F_Q\bigl(\Phi(\rho_\theta)\bigr) \le F_Q(\rho_\theta),
$$

with equality whenever $\Phi(\rho) = V \rho V^*$ for an isometry $V : \mathcal{H}_A \to \mathcal{H}_B$ ($V^* V = I_A$). More generally, by Petz's classification of monotone Riemannian metrics on the positive definite state manifold, the SLD quantum Fisher metric is the minimal monotone metric (Petz 1996, Theorem 5).

## Proof sketch

Let $L_\theta'$ be an SLD for $\sigma_\theta = \Phi(\rho_\theta)$, so $\Phi(\partial_\theta \rho_\theta) = \frac{1}{2}(\sigma_\theta L_\theta' + L_\theta' \sigma_\theta)$. By Kadison's Schwarz inequality for the unital completely positive Hilbert–Schmidt adjoint $\Phi^*$, $\Phi^*((L_\theta')^2) \ge (\Phi^*(L_\theta'))^2$. Substituting the Hermitian operator $X = \Phi^*(L_\theta')$ into the variational identity $F_Q(\rho_\theta) = \sup_{Y = Y^\dagger}\bigl(2\operatorname{Tr}((\partial_\theta \rho_\theta) Y) - \operatorname{Tr}(\rho_\theta Y^2)\bigr)$ gives

$$
F_Q(\rho_\theta) \ge 2\operatorname{Tr}\bigl((\partial_\theta \rho_\theta)\Phi^*(L_\theta')\bigr) - \operatorname{Tr}\bigl(\rho_\theta (\Phi^*(L_\theta'))^2\bigr) \ge 2\operatorname{Tr}\bigl(\Phi(\partial_\theta \rho_\theta) L_\theta'\bigr) - \operatorname{Tr}\bigl(\Phi(\rho_\theta)(L_\theta')^2\bigr) = F_Q(\sigma_\theta).
$$

If $\Phi(\rho) = V \rho V^*$ is isometric, the recovery channel $\Psi(Y) = V^* Y V + \operatorname{Tr}((I - VV^*)Y)\,\tau_0$ satisfies $\Psi \circ \Phi = \mathrm{id}$, so applying monotonicity twice gives $F_Q(\rho_\theta) = F_Q(\Psi(\Phi(\rho_\theta))) \le F_Q(\Phi(\rho_\theta)) \le F_Q(\rho_\theta)$.

## Depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)

## Proof depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)

## Sources

- D. Petz, *Monotone metrics on matrix spaces*, Linear Algebra Appl. 244 (1996), 81–96, Theorem 5. <https://doi.org/10.1016/0024-3795(94)00211-8>
- A. Fujiwara, *Quantum channel identification problem*, Phys. Rev. A 63 (2001), 042304, Section II. <https://doi.org/10.1103/PhysRevA.63.042304>
