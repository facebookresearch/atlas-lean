# Aharonov–Bohm phase as the holonomy of the vector potential

**Theorem.** In a region where the magnetic field vanishes, the phase factor $\exp\!\big(\tfrac{iq}{\hbar}\int_\gamma A \cdot dl\big)$ along a path depends only on the path's homotopy class and is unchanged by single-valued gauge transformations. Around an impenetrable solenoid of flux $\Phi$, two paths passing on opposite sides acquire relative phase $e^{iq\Phi/\hbar}$, although no Lorentz force acts on either.

Setting. $q \in \mathbb{R}$ is the charge, $\hbar > 0$. $\Omega \subset \mathbb{R}^3$ is open and $A \in C^1(\Omega, \mathbb{R}^3)$ has $\nabla \times A = 0$ on $\Omega$, so $B = 0$ in $\Omega$. For a piecewise $C^1$ path $\gamma$ in $\Omega$ let $P(\gamma) = \exp\big(\tfrac{iq}{\hbar}\int_\gamma A \cdot dl\big)$.

1. Homotopy invariance. If $\gamma_1, \gamma_2$ have the same endpoints and are homotopic in $\Omega$ with endpoints fixed, $P(\gamma_1) = P(\gamma_2)$. On a simply connected open $W \subset \Omega$, $A = \nabla\lambda$ for some $\lambda \in C^2(W)$, and $P(\gamma) = e^{iq(\lambda(y) - \lambda(x))/\hbar}$ for paths in $W$ from $x$ to $y$.
2. Gauge invariance. If $\chi \in C^2(\Omega)$ is single-valued and $A' = A + \nabla\chi$, then $P'(\gamma) = e^{iq(\chi(y) - \chi(x))/\hbar} P(\gamma)$; for closed loops $P'(\gamma) = P(\gamma)$.
3. Solenoid value. Let $\Omega = \{(x, y, z) : x^2 + y^2 > R_0^2\}$, and suppose $A$ is the restriction to $\Omega$ of some $A_{\mathrm{full}} \in C^1(\mathbb{R}^3, \mathbb{R}^3)$ with $\nabla \times A_{\mathrm{full}} = B$, where $B = B_z(x, y)\, e_z$ is supported in $\{x^2 + y^2 \le R_0^2\}$ and $\Phi = \int_{\mathbb{R}^2} B_z\, dx\, dy$. Then $\oint_C A \cdot dl = n\Phi$ for every closed loop $C$ in $\Omega$ winding $n$ times around the $z$-axis.
4. Two-path phase (ideal model). Suppose a beam from $x$ to $y$ is split into two parts following paths $\gamma_1, \gamma_2$ in $\Omega$ with $\gamma_1 \gamma_2^{-1}$ winding once around the solenoid, and that each partial amplitude in the presence of $A$ is the field-free amplitude multiplied by $P(\gamma_j)$ (the electrons never enter the solenoid, and each beam lies in a simply connected tube where part 1 applies). Then the relative phase factor is $P(\gamma_1)/P(\gamma_2) = e^{iq\Phi/\hbar}$, and the interference pattern is unchanged exactly when $q\Phi/(2\pi\hbar) \in \mathbb{Z}$.
5. No local force. The Lorentz force $q\, v \times B$ vanishes on $\Omega$, so every classical trajectory in $\Omega$ is the same for all values of $\Phi$; the effect is carried by the gauge-invariant holonomy $e^{iq\Phi/\hbar}$, which the field in $\Omega$ does not determine.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1 is the homotopy invariance of line integrals of a closed $C^1$ one-form, proved by the planar Green theorem on the homotopy square, never on a surface spanning a loop. Part 3 first deforms $C$ inside $\Omega$ to the $n$-fold circle of radius $R > R_0$ in a horizontal plane (part 1), then applies Stokes's theorem to $A_{\mathrm{full}}$ on the flat disc of radius $R$ in $\mathbb{R}^3$: that disc crosses the solenoid, where $A_{\mathrm{full}}$ is still defined, which is why the flux enters. No surface inside $\Omega$ spans a loop with $n \neq 0$, so Stokes's theorem cannot be applied within $\Omega$, and indeed $\oint_C A \cdot dl \neq 0$ while $\nabla \times A = 0$ there. Outside the solenoid one may take $A = \frac{\Phi}{2\pi}\nabla\varphi$ with $\varphi$ the azimuthal angle, a gradient only locally. In the language of connections, $-\tfrac{iq}{\hbar} A$ is a flat connection on the trivial $U(1)$ bundle over $\Omega$ and $e^{iq\Phi/\hbar}$ is its holonomy around the generator of $\pi_1(\Omega) \cong \mathbb{Z}$ (Wu and Yang). The hypothesis in part 4 is a modelling assumption of the ideal experiment; a full scattering analysis (Aharonov and Bohm's exact solution) and the electron-holography experiment of Tonomura and coworkers with a shielded toroidal magnet support it. The [ring spectrum](aharonov-bohm-ring-spectrum.md) shows the same holonomy in bound states.

## Sources

- Y. Aharonov and D. Bohm, "Significance of electromagnetic potentials in the quantum theory", Physical Review 115 (1959), 485–491. https://doi.org/10.1103/PhysRev.115.485
- W. Ehrenberg and R. E. Siday, "The refractive index in electron optics and the principles of dynamics", Proceedings of the Physical Society B 62 (1949), 8–21. https://doi.org/10.1088/0370-1301/62/1/303
- T. T. Wu and C. N. Yang, "Concept of nonintegrable phase factors and global formulation of gauge fields", Physical Review D 12 (1975), 3845–3857. https://doi.org/10.1103/PhysRevD.12.3845
- A. Tonomura, N. Osakabe, T. Matsuda, T. Kawasaki, J. Endo, S. Yano and H. Yamada, "Evidence for Aharonov-Bohm effect with magnetic field completely shielded from electron wave", Physical Review Letters 56 (1986), 792–795. https://doi.org/10.1103/PhysRevLett.56.792
