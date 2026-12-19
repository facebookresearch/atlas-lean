# Hartmann-Hahn Cross-Polarization Matching

For two dipolar-coupled spin species each spin-locked by resonant fields, the flip-flop part of their coupling survives averaging in the doubly rotating frame exactly when the nutation frequencies match, enabling energy-conserving polarization transfer; spin-temperature equilibration then enhances the rare spin by up to $\gamma_I/\gamma_S$.

Let spins $I$ and $S$ (spin-1/2, possibly many of each) be irradiated on resonance with nutation frequencies $\omega_{1I}=|\gamma_IB_{1I}|>0$ and $\omega_{1S}=|\gamma_SB_{1S}|>0$ along the $x$ axes of their respective rotating frames, and couple through the heteronuclear secular term $H_{IS}=\sum_{(i,s)}b_{is}\,2I_{iz}S_{sz}$ ($\hbar=1$). In the interaction frame of the spin-lock Hamiltonian $-\omega_{1I}I_x-\omega_{1S}S_x$, the long-time average

$$
\bar H_{IS}=\lim_{T\to\infty}\frac1T\int_0^T e^{-i(\omega_{1I}I_x+\omega_{1S}S_x)t}H_{IS}\,e^{i(\omega_{1I}I_x+\omega_{1S}S_x)t}\,dt
$$

equals $\sum_{(i,s)}b_{is}(I_{iz}S_{sz}+I_{iy}S_{sy})$ if $\omega_{1I}=\omega_{1S}$ and $0$ otherwise. The nonzero average commutes with $I_x+S_x$ and exchanges $I_x$ and $S_x$ polarization. Suppose further that $N_I$ abundant spins $I$ are spin-locked with their thermal polarization $p_{I0}=\tfrac12\beta_L\gamma_IB_0$ (high-temperature limit, lattice inverse temperature $\beta_L$), the $N_S$ spins $S$ start with zero $x$ polarization, matching holds, and the coupled system reaches a common spin temperature in the doubly rotating frame while conserving its energy. Then the final $S$ polarization relative to its thermal value $p_{S0}=\tfrac12\beta_L\gamma_SB_0$ is

$$
\frac{p_S}{p_{S0}}=\frac{\gamma_I}{\gamma_S}\,\frac1{1+N_S/N_I}<\frac{\gamma_I}{\gamma_S}.
$$

## Context

Cross-polarization is the standard way to boost the weak signals of $^{13}$C and $^{15}$N in solids by borrowing proton polarization, and with magic-angle spinning it underlies most biomolecular solid-state NMR.

## Depends on

None.

## Proof depends on

None.

## Expansion

In the interaction frame $I_z(t)=I_z\cos\omega_{1I}t+I_y\sin\omega_{1I}t$ up to sign convention, and similarly for $S$; the product $I_zS_z$ then contains terms oscillating at $\omega_{1I}\pm\omega_{1S}$, and with both frequencies positive only the difference can vanish, leaving $\tfrac12(I_zS_z+I_yS_y)$ at matching. Written with raising and lowering operators about $x$, this is a flip-flop term, which commutes with $I_x+S_x$. At matching the doubly-rotating-frame energy is proportional to $\langle I_x+S_x\rangle$, and with high-temperature Curie polarizations conservation gives the common polarization $p_{I0}N_I/(N_I+N_S)$, divided by $p_{S0}$. Prerequisites are interaction-frame averaging (zeroth-order average Hamiltonian), the high-temperature spin-temperature hypothesis, and spin-locking in the rotating frame.

## Sources

- S. R. Hartmann, E. L. Hahn, Nuclear Double Resonance in the Rotating Frame, Phys. Rev. 128, 2042-2053 (1962), [doi:10.1103/PhysRev.128.2042](https://doi.org/10.1103/PhysRev.128.2042)
