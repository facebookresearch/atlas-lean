# Landauer–Büttiker Formula and Fisher–Lee Transmission Relation

For noninteracting electrons crossing a finite scatterer between reservoirs, the steady current is an energy integral of a transmission function, the Fisher–Lee relation writes that transmission as $\mathrm{Tr}[\Gamma_LG^{r}\Gamma_RG^{a}]$, and the linear conductance is $(2e^{2}/h)T(E_F)$.

Let the central region (for example a molecule) carry a Hermitian $n\times n$ single-particle Hamiltonian $H_C$, coupled to semi-infinite noninteracting leads $\alpha\in\{1,\dots,K\}$ held at Fermi functions $f_\alpha(E)=(1+e^{(E-\mu_\alpha)/k_BT})^{-1}$. Let $\Sigma^{r}_\alpha(E)$ be the retarded lead self-energies (boundary values from the upper half-plane), $\Sigma^{a}_\alpha=(\Sigma^{r}_\alpha)^{\dagger}$, and

$$
\Gamma_\alpha=i\left(\Sigma^{r}_\alpha-\Sigma^{a}_\alpha\right)\succeq0,\qquad G^{r}(E)=\Big(E-H_C-\sum_\alpha\Sigma^{r}_\alpha(E)\Big)^{-1},\qquad G^{a}=(G^{r})^{\dagger} .
$$

Assume spin degeneracy, that $G^{r}(E)$ exists for almost every real $E$, that the coupled system has no bound states, and that the current is the long-time steady state. Define $T_{\alpha\beta}(E)=\mathrm{Tr}[\Gamma_\alpha G^{r}\Gamma_\beta G^{a}]$ and, for two leads $L,R$, $T(E)=T_{LR}(E)$.

**Theorem.** (i) (Fisher–Lee) $T_{\alpha\beta}(E)=\mathrm{Tr}[t_{\alpha\beta}^{\dagger}t_{\alpha\beta}]$, where $t_{\alpha\beta}$ is the block of the unitary on-shell scattering matrix from the open channels of lead $\beta$ to those of lead $\alpha$; hence $0\le T_{\alpha\beta}(E)\le\min(N_\alpha(E),N_\beta(E))$ with $N_\alpha$ the number of open channels. (ii) The steady current from $L$ to $R$ in a two-terminal junction is

$$
I=\frac{2e}{h}\int_{-\infty}^{\infty}T(E)\left[f_L(E)-f_R(E)\right]dE .
$$

(iii) If $T$ is continuous at $E_F$, the zero-temperature linear conductance is $G=(2e^{2}/h)\,T(E_F)$. (iv) If in a magnetic field $B$ one has $H_C(B)^{\mathsf T}=H_C(-B)$ and $\Sigma^{r}_\alpha(B)^{\mathsf T}=\Sigma^{r}_\alpha(-B)$, then $T_{\alpha\beta}(E,B)=T_{\beta\alpha}(E,-B)$, so the multiterminal conductances obey $G_{\alpha\beta}(B)=G_{\beta\alpha}(-B)$.

## Context

The Landauer–Büttiker picture of conductance as transmission is the basic framework for electron transport through single molecules and nanostructures, and its Green's-function form is how molecular-junction conductances are computed from electronic-structure Hamiltonians.

## Depends on

None.

## Proof depends on

None.

## Expansion

Partitioning the full Hamiltonian into leads and central region and eliminating the leads gives the self-energies and $G^{r}$. Scattering states incoming from lead $\beta$ are obtained via the Lippmann–Schwinger equation, and their amplitude in lead $\alpha$ is expressed through $G^{r}$ and the lead surface Green's functions, giving $t_{\alpha\beta}$ with $\mathrm{Tr}[t^{\dagger}t]=\mathrm{Tr}[\Gamma_\alpha G^{r}\Gamma_\beta G^{a}]$; unitarity of the scattering matrix bounds $T$. Occupying incoming states with the reservoir Fermi functions and computing the current through a lead cross-section gives (ii), and differentiating at zero bias gives (iii). For (iv), transposition and cyclicity of the trace convert $T_{\alpha\beta}(B)$ into $T_{\beta\alpha}(-B)$. Prerequisites are the partitioning (Schur-complement) identity, existence of boundary values of lead Green's functions, the scattering-state construction, and current conservation.

## Sources

- D. S. Fisher, P. A. Lee, Relation between conductivity and transmission matrix, Phys. Rev. B 23 (1981) 6851–6854. [doi:10.1103/PhysRevB.23.6851](https://doi.org/10.1103/PhysRevB.23.6851)
- M. Büttiker, Y. Imry, R. Landauer, S. Pinhas, Generalized many-channel conductance formula with application to small rings, Phys. Rev. B 31 (1985) 6207–6215. [doi:10.1103/PhysRevB.31.6207](https://doi.org/10.1103/PhysRevB.31.6207)
