# Delay-induced metastability in whole-brain coupled Wilson–Cowan connectomes

Adding finite axonal conduction delays to a refractory-free coupled Wilson–Cowan connectome with uniform row sums replaces the algebraic linearization by a transcendental characteristic quasipolynomial that can undergo delay-induced Hopf bifurcations at sufficiently strong coupling.

**Theorem.** Consider the refractory-free ($r_E = r_I = 0$) $N$-region coupled Wilson–Cowan connectome with uniform external inputs $P_k \equiv P$, $Q_k \equiv Q$, constant row sums $\sum_{j=1}^N C_{kj} = c_0 > 0$, and finite inter-regional axonal conduction delays $\tau_{kj} = d_{kj} / v_{\mathrm{cond}} > 0$ replacing $E_j(t)$ by $E_j(t - \tau_{kj})$ in the excitatory coupling sum. Let $(E^*, I^*)$ be a spatially uniform equilibrium solving $E^* = S_E((c_{EE} + \kappa c_0)E^* - c_{EI} I^* + P)$ and $I^* = S_I(c_{IE} E^* - c_{II} I^* + Q)$, with slope $s_E$ evaluated at the coupled drive $(c_{EE} + \kappa c_0)E^* - c_{EI} I^* + P$ and local Jacobian $J_{\mathrm{loc}}$ having entries $(c_{EE} s_E - 1)/\tau_E$, $-c_{EI} s_E/\tau_E$, $c_{IE} s_I/\tau_I$, and $-(c_{II} s_I + 1)/\tau_I$. Linearizing around $(E^*\mathbf{1}, I^*\mathbf{1})$ gives the delay-differential characteristic quasipolynomial

$$
\det\!\left(\lambda I_{2N} - I_N \otimes J_{\mathrm{loc}} - M(\lambda)\right) = 0,
$$

where $M(\lambda)$ has excitatory-to-excitatory entries $\kappa s_E C_{kj} e^{-\lambda\tau_{kj}} / \tau_E$ (and zeros in the other three $N \times N$ blocks). For sufficiently strong coupling $\kappa > 0$, increasing conduction delays can push complex conjugate root pairs across the imaginary axis even when the undelayed equilibrium is linearly stable, yielding delay-induced collective oscillations (and, in noisy numerical simulations near threshold, metastable resting-state functional clusters).

## Depends on

- [Coupled macroscale Wilson–Cowan connectome network model](coupled-wilson-cowan-connectome-model.md)
- [Purely imaginary eigenvalue (Hopf onset) criterion for a Wilson–Cowan node](single-node-wilson-cowan-hopf-bifurcation-criterion.md)

## Proof depends on

- [Coupled macroscale Wilson–Cowan connectome network model](coupled-wilson-cowan-connectome-model.md)
- [Purely imaginary eigenvalue (Hopf onset) criterion for a Wilson–Cowan node](single-node-wilson-cowan-hopf-bifurcation-criterion.md)

## Expansion

1. Formulate the infinite-dimensional delay-differential state space $C([-\tau_{\max}, 0], \mathbb{R}^{2N})$ for the delayed Wilson–Cowan connectome and prove forward box invariance and global existence.
2. Derive the exact characteristic quasipolynomial for uniform and heterogeneous delays $\tau_{kj}$, and compute the delay-induced Hopf critical curve $\kappa_c(\tau)$ for a single uniform delay $\tau > 0$.
3. Reduce the weakly coupled near-Hopf delayed connectome to a system of delay-coupled Stuart–Landau / phase oscillators and characterize the resulting metastable phase-cluster transitions.

## Sources

- G. Deco, V. Jirsa, A. R. McIntosh, O. Sporns, and R. Kötter, "Key role of coupling, delay, and noise in resting brain fluctuations," *Proceedings of the National Academy of Sciences* 106(25) (2009), 10302–10307. <https://doi.org/10.1073/pnas.0901831106>
- J. Cabral, E. Hugues, O. Sporns, and G. Deco, "Role of local network oscillations in resting-state functional connectivity," *NeuroImage* 57(1) (2011), 130–139. <https://doi.org/10.1016/j.neuroimage.2011.04.010>
