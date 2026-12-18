# Ramsey Theory of Indirect Nuclear Spin-Spin Coupling

In a nonrelativistic closed-shell molecule, electron-mediated coupling of two nuclear spins appears as $hI_N\cdot J_{NM}I_M$, where $J_{NM}$ is a second-order sum of diamagnetic spin-orbit, paramagnetic spin-orbit, Fermi-contact and spin-dipolar terms; only its isotropic part survives isotropic tumbling.

Let $H_0$ be as for the shielding theorem, with nondegenerate real singlet ground state $|0\rangle$. Nuclei $N\neq M$ carry point moments $\gamma_N\hbar I_N$, $\gamma_M\hbar I_M$; electrons have spins $s_k$, $g_e>0$, $\mu_B=e\hbar/2m$. The hyperfine perturbation is $H^{(1)}=\sum_{K\in\{N,M\}}I_K\cdot h_K$ plus the bilinear term $I_N\cdot h^{\mathrm{DSO}}_{NM}I_M$, where $h_K=h_K^{\mathrm{PSO}}+h_K^{\mathrm{FC}}+h_K^{\mathrm{SD}}$:

$$
h_K^{\mathrm{PSO}}=\frac{\mu_0}{4\pi}\frac{e\hbar\gamma_K}{m}\sum_k\frac{r_{kK}\times p_k}{|r_{kK}|^3},\qquad h_K^{\mathrm{FC}}=\frac{\mu_0}{4\pi}\frac{8\pi}{3}g_e\mu_B\gamma_K\hbar\sum_k\delta(r_{kK})\,s_k,
$$

$$
h_K^{\mathrm{SD}}=\frac{\mu_0}{4\pi}g_e\mu_B\gamma_K\hbar\sum_k\frac{3(s_k\cdot r_{kK})r_{kK}-|r_{kK}|^2s_k}{|r_{kK}|^5},\qquad (h^{\mathrm{DSO}}_{NM})_{\alpha\beta}=\Big(\frac{\mu_0}{4\pi}\Big)^2\frac{e^2\hbar^2\gamma_N\gamma_M}{m}\sum_k\frac{(r_{kN}\cdot r_{kM})\delta_{\alpha\beta}-r_{kM,\alpha}r_{kN,\beta}}{|r_{kN}|^3|r_{kM}|^3}.
$$

The term of the second-order ground energy bilinear in $I_N,I_M$ equals $hI_N\cdot J_{NM}I_M$ with

$$
h\,(J_{NM})_{\alpha\beta}=\langle0|(h^{\mathrm{DSO}}_{NM})_{\alpha\beta}|0\rangle-\sum_{n\neq0}\frac{\langle0|h_{N\alpha}|n\rangle\langle n|h_{M\beta}|0\rangle+\mathrm{c.c.}}{E_n-E_0},
$$

assuming the sums converge. For a singlet ground state, PSO couples only to singlet and FC, SD only to triplet excited states, so $J=J^{\mathrm{DSO}}+J^{\mathrm{PSO}}+J^{\mathrm{FC}}+J^{\mathrm{SD}}+J^{\mathrm{FC/SD}}$, and $\operatorname{tr}J^{\mathrm{FC/SD}}=0$. The tensor contains no external field, and its average over all orientations satisfies $\int_{SO(3)}RJR^{\mathsf T}\,dR=J_{\mathrm{iso}}\mathbf 1$ with $J_{\mathrm{iso}}=\tfrac13\operatorname{tr}J$.

## Context

Indirect couplings produce the multiplet splittings of liquid-state NMR and encode bonding, conformation (through Karplus-type relations) and hydrogen bonding.

## Depends on

None.

## Proof depends on

None.

## Expansion

The operators arise from $(p+eA_N+eA_M)^2/2m$ and the electron-spin Zeeman coupling to the nuclear dipole fields, including the contact field $\tfrac{2\mu_0}{3}m_K\delta(r)$. Second-order perturbation theory and selection of the bilinear term give the formula. Spin selection follows because PSO is spin-free while FC and SD are rank-one in total electron spin. The FC/SD cross term is a symmetric traceless contraction of the rank-two spin-dipolar kernel with an isotropic one, hence traceless. The rotational average follows from Schur's lemma for $SO(3)$ acting on $3\times3$ matrices. Prerequisites are perturbation theory with singular (delta and $r^{-3}$) perturbations and convergence of sums over states.

## Sources

- N. F. Ramsey, Electron Coupled Interactions between Nuclear Spins in Molecules, Phys. Rev. 91, 303-307 (1953), [doi:10.1103/PhysRev.91.303](https://doi.org/10.1103/PhysRev.91.303)
