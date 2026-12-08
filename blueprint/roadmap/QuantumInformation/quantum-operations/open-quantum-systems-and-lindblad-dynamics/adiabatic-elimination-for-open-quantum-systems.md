# Second-order adiabatic elimination for open quantum systems

For a two-timescale Lindblad master equation $\mathcal{L}_\varepsilon = \mathcal{L}_0 + \varepsilon \mathcal{L}_1$ with fast decay $L_k = P_g L_k P_e$ from an excited subspace $P_e$ onto a ground subspace $P_g$ and weak coupling $\varepsilon V$, second-order adiabatic elimination yields an effective CPTP Lindblad generator on $P_g$ valid to $O(\varepsilon^2)$.

Consider a finite-dimensional open quantum system $\mathcal{H} = \mathcal{H}_g \oplus \mathcal{H}_e$ with orthogonal projectors $P_g, P_e$ ($P_g + P_e = I$) and a two-timescale GKSL generator

$$
\mathcal{L}_\varepsilon(\rho) = \mathcal{L}_0(\rho) + \varepsilon \mathcal{L}_1(\rho),
$$

where the fast generator $\mathcal{L}_0(\rho) = -i[H_e, \rho] + \sum_k \mathcal{D}[L_k](\rho)$ acts with $H_e = P_e H_e P_e$ and jump operators decaying strictly from the excited subspace into the ground subspace, $L_k = P_g L_k P_e$ (so $L_k P_g = 0$ and $P_e L_k = 0$), and has a spectral gap on the complement of $\mathcal{B}(\mathcal{H}_g)$, while $\varepsilon \mathcal{L}_1(\rho) = -i[\varepsilon V, \rho]$ weakly couples $\mathcal{H}_g$ and $\mathcal{H}_e$ ($V = V_+ + V_-$ with $V_+ = P_e V P_g$ and $V_- = V_+^\dagger = P_g V P_e$).

**(Theorem, Reiter–Sørensen 2012; Azouit–Chittaro–Sarlette–Rouchon 2017).** Define the non-Hermitian excited-subspace Hamiltonian $H_{\mathrm{nh}} = H_e - \frac{i}{2}\sum_k L_k^\dagger L_k$ restricted to $\mathcal{H}_e$, assumed invertible on $\mathcal{H}_e$. Then as $\varepsilon \to 0^+$:

**(1) Effective second-order Lindblad form.** Up to $O(\varepsilon^3)$ corrections in the slow-manifold dynamics on $\mathcal{B}(\mathcal{H}_g)$, the reduced density operator $\rho_g(t) = P_g \rho(t) P_g$ obeys a valid CPTP GKSL master equation $\frac{d}{dt}\rho_g = \mathcal{L}_{\mathrm{eff}}(\rho_g)$ with

$$
\mathcal{L}_{\mathrm{eff}}(\rho_g) = -i[H_{\mathrm{eff}}, \rho_g] + \sum_{k} \mathcal{D}[L_{\mathrm{eff}, k}](\rho_g),
$$

where the effective Hermitian Hamiltonian and effective jump operators on $\mathcal{H}_g$ are

$$
H_{\mathrm{eff}} = -\frac{\varepsilon^2}{2}\, V_- \bigl(H_{\mathrm{nh}}^{-1} + (H_{\mathrm{nh}}^{-1})^\dagger\bigr) V_+, \qquad L_{\mathrm{eff}, k} = -\varepsilon\, L_k H_{\mathrm{nh}}^{-1} V_+.
$$

**(2) General invariant-manifold formulation.** More generally, for any finite-dimensional $\mathcal{L}_\varepsilon = \mathcal{L}_0 + \varepsilon \mathcal{L}_1$ (without requiring $L_k = P_g L_k P_e$) having fast ergodic projection $\mathcal{P}_0 = \lim_{s \to \infty} e^{s\mathcal{L}_0}$ and reduced resolvent $S_0 = -\mathcal{Q}_0 \mathcal{L}_0^{-1} \mathcal{Q}_0$, the invariant slow manifold admits a formal power-series parameterization $\mathcal{K}_\varepsilon(\rho_s) = \sum_{n \ge 0} \varepsilon^n \mathcal{K}_n(\rho_s)$ with reduced dynamics $\dot{\rho}_s = \bigl(\varepsilon \mathcal{P}_0 \mathcal{L}_1 \mathcal{P}_0 + \varepsilon^2 \mathcal{P}_0 \mathcal{L}_1 S_0 \mathcal{L}_1 \mathcal{P}_0 + O(\varepsilon^3)\bigr)(\rho_s)$, which takes GKSL form at second order whenever $\mathcal{K}_0$ is an isometric embedding of a slow code space (Azouit–Chittaro–Sarlette–Rouchon 2017, Section 3).

## Proof sketch

Write the master equation in block form for $\rho_{gg} = P_g \rho P_g$, $\rho_{eg} = P_e \rho P_g$, $\rho_{ge} = \rho_{eg}^\dagger$, and $\rho_{ee} = P_e \rho P_e$. Because $L_k = P_g L_k P_e$, we have $P_e L_k \rho L_k^\dagger P_g = 0$ and $P_e L_k \rho L_k^\dagger P_e = 0$, so the off-diagonal coherence obeys $\dot{\rho}_{eg} = -i H_{\mathrm{nh}} \rho_{eg} - i \varepsilon V_+ \rho_{gg} + O(\varepsilon^2)$; setting $\dot{\rho}_{eg} \approx 0$ yields the quasi-steady relation $\rho_{eg} = -\varepsilon H_{\mathrm{nh}}^{-1} V_+ \rho_{gg} + O(\varepsilon^2)$. Substituting $\rho_{eg}$ and $\rho_{ge}$ into the excited-state equation gives $-i(H_{\mathrm{nh}}\rho_{ee} - \rho_{ee} H_{\mathrm{nh}}^\dagger) = i\varepsilon(V_+ \rho_{ge} - \rho_{eg} V_-) + O(\varepsilon^3)$, solved identically by $\rho_{ee} = \varepsilon^2 H_{\mathrm{nh}}^{-1} V_+ \rho_{gg} V_- (H_{\mathrm{nh}}^{-1})^\dagger + O(\varepsilon^3)$. Inserting $\rho_{eg}, \rho_{ge}, \rho_{ee}$ into $\dot{\rho}_{gg} = -i\varepsilon(V_- \rho_{eg} - \rho_{ge} V_+) + \sum_k L_k \rho_{ee} L_k^\dagger$ yields precisely $-i[H_{\mathrm{eff}}, \rho_{gg}] + \sum_k \mathcal{D}[L_{\mathrm{eff}, k}](\rho_{gg})$, where each $L_{\mathrm{eff}, k}$ maps $\mathcal{H}_g \to \mathcal{H}_g$.

## Depends on

- [Quantum Zeno dynamics and projected unitary evolution](quantum-zeno-dynamics-and-projected-evolution.md)

## Proof depends on

- [Quantum Zeno dynamics and projected unitary evolution](quantum-zeno-dynamics-and-projected-evolution.md)
- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)

## Sources

- F. Reiter and A. S. Sørensen, *Effective operator formalism for open quantum systems*, Phys. Rev. A 85 (2012), 032111, Section II, equations (15)–(16). [https://doi.org/10.1103/PhysRevA.85.032111](https://doi.org/10.1103/PhysRevA.85.032111)
- R. Azouit, F. Chittaro, A. Sarlette and P. Rouchon, *Towards generic adiabatic elimination for bipartite open quantum systems*, Quantum Sci. Technol. 2 (2017), 044011, Section 3. [https://doi.org/10.1088/2058-9565/aa7f3f](https://doi.org/10.1088/2058-9565/aa7f3f)
