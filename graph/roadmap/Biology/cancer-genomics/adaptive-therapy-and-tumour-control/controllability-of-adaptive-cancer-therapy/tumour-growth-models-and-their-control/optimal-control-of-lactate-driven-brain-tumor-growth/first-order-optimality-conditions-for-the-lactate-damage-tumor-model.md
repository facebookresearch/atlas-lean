# First-order optimality conditions for the lactate-damage tumor model

Consider the brain tumor control problem with cytotoxic control $\chi_1$, lactate-targeting control $\chi_2$, state $(\varphi,\sigma,\mathbf{u},z)$ (tumor density, lactate, displacement, damage), admissible set $\mathcal{U}_{ad}$, with lower threshold $\underline{\chi}_2 \ge 0$ a.e. in $Q$, and tracking cost $\mathcal{J}$ with weights $\alpha_1,\dots,\alpha_9 \ge 0$, as in the existence result, under the hypotheses (H1)–(H12) stated there. Let $\mathcal{S} : \boldsymbol{\chi} \mapsto (\varphi,\sigma,\mathbf{u},z)$ be the control-to-state operator.

**Theorem.**

1. (Differentiability) Let $R > 0$ be such that $\mathcal{U}_{ad}$ lies in the ball $\mathcal{U}_R = \{\boldsymbol{\chi} \in \mathcal{U} : \|\boldsymbol{\chi}\|_{\mathcal{U}} < R\}$ of $\mathcal{U} = [L^2(0,T;H^1(\Omega)) \cap L^\infty(Q)] \times L^\infty(Q)$, and let $\mathcal{U}_R^+ = \{\boldsymbol{\chi} \in \mathcal{U}_R : \chi_2 \ge 0 \text{ a.e. in } Q\}$, on which $\mathcal{S}$ is defined. At every $\boldsymbol{\chi} \in \mathcal{U}_{ad}$, $\mathcal{S}$ is Fréchet differentiable relative to $\mathcal{U}_R^+$: $\mathcal{S}(\boldsymbol{\chi} + \mathbf{h}) - \mathcal{S}(\boldsymbol{\chi}) - D\mathcal{S}(\boldsymbol{\chi})\mathbf{h} = o(\|\mathbf{h}\|_{\mathcal{U}})$ in the norm of the source's state space $\mathcal{V}$, as $\mathbf{h} \to 0$ with $\boldsymbol{\chi} + \mathbf{h} \in \mathcal{U}_R^+$, where $D\mathcal{S}(\boldsymbol{\chi})\mathbf{h} = (\xi,\rho,\boldsymbol{\omega},\zeta)$ is the unique solution of the state system linearized at $\mathcal{S}(\boldsymbol{\chi})$ with direction $\mathbf{h}$ and zero initial data.
2. (Adjoint system) For an optimal control $\boldsymbol{\chi}^*$ with state $(\varphi^*,\sigma^*,\mathbf{u}^*,z^*)$ the backward adjoint system (the source's (6.1)-(6.3))

$$\begin{aligned} -\partial_t q - \Delta q &= a_1 q + b_1 r + d_1 s + \mathfrak{c}_1 : \varepsilon(\mathbf{v}) + \alpha_1(\varphi^* - \varphi_Q) + \tfrac{\alpha_6}{2}\,\partial_\varphi\gamma(\varphi^*)\,\varepsilon(\mathbf{u}^*) : \varepsilon(\mathbf{u}^*), \\ -\partial_t r - \Delta r &= a_2 q + b_2 r + \alpha_4(\sigma^* - \sigma_Q), \\ -\operatorname{div}\big[-\mathbb{A}\,\varepsilon(\partial_t\mathbf{v}) + \mathbb{B}(\varphi^*,z^*)\,\varepsilon(\mathbf{v})\big] &= -\operatorname{div}\big[\mathfrak{d}_2\, s + \alpha_6\,\gamma(\varphi^*)\,\varepsilon(\mathbf{u}^*)\big], \\ -\partial_t s - \Delta s &= a_3 q + b_3 r + d_3 s + \mathfrak{c}_2 : \varepsilon(\mathbf{v}) + \alpha_7(z^* - z_Q) \end{aligned}$$

in $Q$, with $\partial_\nu q = 0$, $\partial_\nu r = -r$, $\mathbf{v} = 0$, $\partial_\nu s = 0$ on $\partial\Omega \times (0,T)$, has a unique weak solution $(q, r, \mathbf{v}, s)$ with terminal data

$$q(T) = \alpha_2(\varphi^*(T) - \varphi_\Omega) + \alpha_3, \qquad r(T) = \alpha_5(\sigma^*(T) - \sigma_\Omega), \qquad \mathbf{v}(T) = 0, \qquad s(T) = \alpha_8.$$

Here the coefficients are those of the source's linearized system, evaluated at $(\varphi,\sigma,\mathbf{u},z) = (\varphi^*,\sigma^*,\mathbf{u}^*,z^*)$ and $\boldsymbol{\chi} = \boldsymbol{\chi}^*$, with $K(\varphi,\sigma,z) = \frac{k_1(\varphi,z)\,\sigma}{k_2(\varphi,z) + \sigma}$:

$$\begin{aligned} a_1 &= \big(p(\sigma,z) - \chi_1\big)\Big(1 - \frac{2\varphi}{N}\Big) - g(\sigma,z), \quad a_2 = \varphi\Big(1 - \frac{\varphi}{N}\Big)\partial_\sigma p(\sigma,z) - \varphi\,\partial_\sigma g(\sigma,z), \quad a_3 = \varphi\Big(1 - \frac{\varphi}{N}\Big)\partial_z p(\sigma,z) - \varphi\,\partial_z g(\sigma,z), \\ b_1 &= -\partial_\varphi K(\varphi,\sigma,z) + \chi_2\,\partial_\varphi S(\varphi,z), \quad b_2 = -\partial_\sigma K(\varphi,\sigma,z), \quad b_3 = -\partial_z K(\varphi,\sigma,z) + \chi_2\,\partial_z S(\varphi,z), \\ \mathfrak{c}_1 &= -\partial_\varphi\mathbb{B}(\varphi,z)\,\varepsilon(\mathbf{u}), \quad \mathfrak{c}_2 = -\partial_z\mathbb{B}(\varphi,z)\,\varepsilon(\mathbf{u}), \quad d_1 = -\partial_\varphi\Psi(\varphi,\varepsilon(\mathbf{u})), \quad \mathfrak{d}_2 = -\partial_\varepsilon\Psi(\varphi,\varepsilon(\mathbf{u})), \quad d_3 = -\beta'(z) - \pi'(z). \end{aligned}$$

3. (Variational inequality) Every optimal control satisfies, for all $\boldsymbol{\chi} = (\chi_1,\chi_2) \in \mathcal{U}_{ad}$,

$$-\int_Q \varphi^*\Big(1 - \frac{\varphi^*}{N}\Big)(\chi_1 - \chi_1^*)\, q + \int_Q S(\varphi^*, z^*)(\chi_2 - \chi_2^*)\, r + \alpha_9 \int_Q \boldsymbol{\chi}^* \cdot (\boldsymbol{\chi} - \boldsymbol{\chi}^*) \ge 0.$$

(The source's Theorem 6.2 prints the last term as $\alpha_9 \int_Q \boldsymbol{\chi} \cdot (\boldsymbol{\chi} - \boldsymbol{\chi}^*)$. The derivative of $\frac{\alpha_9}{2}\|\boldsymbol{\chi}\|^2_{L^2(Q)}$ at $\boldsymbol{\chi}^*$ in the direction $\boldsymbol{\chi} - \boldsymbol{\chi}^*$ is $\alpha_9 \int_Q \boldsymbol{\chi}^* \cdot (\boldsymbol{\chi} - \boldsymbol{\chi}^*)$, as written here; the printed form follows from this one, since the two differ by $\alpha_9\|\boldsymbol{\chi} - \boldsymbol{\chi}^*\|^2_{L^2(Q)} \ge 0$.) In particular, when $\alpha_9 > 0$, $\chi_2^*$ is the pointwise projection of $-S(\varphi^*, z^*)\,r/\alpha_9$ onto $[\underline{\chi}_2, \overline{\chi}_2]$, and $\chi_1^*$ is the $L^2(Q)$-projection of $\varphi^*(1 - \varphi^*/N)\,q/\alpha_9$ onto $\mathcal{U}^1_{ad}$, which is not pointwise in general because of the $L^2(0,T;H^1(\Omega))$-ball constraint.

## Depends on

- [Existence of optimal chemotherapy and lactate-targeting controls](../../exists-optimal-control.md)
- [Existence and uniqueness of weak solutions of the lactate–damage system](../../exists-unique-weak-solution-2.md)
- [Control space `U`](../../is-control.md)
- [Bounded control](../../control-bound.md)

## Remarks

The source states the differentiability of $\mathcal{S}$ on the whole ball (Theorem 5.1: "The control-to-state operator $\mathcal{S} : \mathcal{U} \to \mathcal{V}$ is Fréchet differentiable in $\mathcal{U}_R$"), with $\mathcal{U}_R \supseteq \mathcal{U}_{ad}$ an open ball of $\mathcal{U}$ (Remark 1.1), and these results for thresholds of any sign (Section 1); these claims fail as printed, see the Expansion.

## Expansion

Since $\mathcal{U}_{ad}$ is convex, optimality gives $D(\mathcal{J}\circ\mathcal{S})(\boldsymbol{\chi}^*)(\boldsymbol{\chi} - \boldsymbol{\chi}^*) \ge 0$. Fréchet differentiability of $\mathcal{S}$ is proved by showing the remainder $\mathcal{S}(\boldsymbol{\chi}+\mathbf{h}) - \mathcal{S}(\boldsymbol{\chi}) - (\xi,\rho,\boldsymbol{\omega},\zeta)$ is $o(\|\mathbf{h}\|)$, using the uniform bounds and the separation of $z$ from $0$ and $1$ (so the damage nonlinearity is smooth along the trajectory). The adjoint system is chosen so that integrating its pairing with the linearized system eliminates the linearized states, leaving only the terms where the controls enter: the cytotoxic control through $-\chi_1\varphi(1 - \varphi/N)$ and the lactate drug through $\chi_2 S(\varphi,z)$.

The source's printed claims fail (derived here, not stated in the source). Take $k_1 \equiv 0$, $S \equiv S^* > 0$, $\sigma_0 = \sigma_\Gamma = 0$ and the thresholds $\underline{\chi}_1 = \overline{\chi}_1 = 0$, $\underline{\chi}_2 = 0$, $\overline{\chi}_2 = 1$, so that $(0, 0) \in \mathcal{U}_{ad}$. Every open subset of $\mathcal{U}$ containing $\mathcal{U}_{ad}$ contains $(0, -\varepsilon)$ for small $\varepsilon > 0$, and for that control a solution would satisfy $\frac{d}{dt}\int_\Omega \sigma = -\int_{\partial\Omega} \sigma - \varepsilon S^*|\Omega| \le -\varepsilon S^*|\Omega|$ when $\sigma \ge 0$, by (2.26b) with test function $1$, while $\int_\Omega \sigma(0) = 0$; so no solution has $\sigma \ge 0$, $\mathcal{S}$ has no value at $(0, -\varepsilon)$, and it is differentiable on no open set containing $\mathcal{U}_{ad}$. Without $\underline{\chi}_2 \ge 0$, the thresholds $\underline{\chi}_2 = \overline{\chi}_2 = -1$ give $\mathcal{U}_{ad} = \{(0, -1)\}$, at whose only control $\mathcal{S}$ has no value.

## Sources

- Giulia Cavalleri, Alain Miranville, "Optimal control on a brain tumor growth model with lactate metabolism, viscoelastic effects, and tissue damage", Discrete and Continuous Dynamical Systems – B 32 (2026), 219–245, <https://doi.org/10.3934/dcdsb.2025129>; numbering, page numbers and quotations as in arXiv:2503.17049 (v1), the version read: Section 1 (the sets $\mathcal{U}$, $\mathcal{U}_{ad}$ and $\mathcal{U}_R$, Remark 1.1), Definition 2.5 and (2.26b), Theorem 2.6, Section 4 (linearized system and its coefficients), Proposition 4.2, Theorem 5.1 with its proof, Corollary 5.2, adjoint system (6.1)–(6.3) and Proposition 6.1, Theorem 6.2, <https://doi.org/10.48550/arXiv.2503.17049>.
- Giulia Cavalleri, Pierluigi Colli, Alain Miranville, Elisabetta Rocca, "On a brain tumor growth model with lactate metabolism, viscoelastic effects, and tissue damage", Nonlinear Analysis: Real World Applications 87 (2026), 104419, <https://doi.org/10.1016/j.nonrwa.2025.104419>, cited by the first source for the well-posedness of the state system; numbering as in arXiv:2502.02126 (v1), the version read: (A2), (2.10), Proposition 3.8 and estimate (3.16), <https://doi.org/10.48550/arXiv.2502.02126>.
