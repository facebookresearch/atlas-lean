# Free energy identity for solute diffusion and osmotic water flow across a moving membrane

**Model.** Fix times $a<b$. A bounded nonempty domain $\Omega\subset\mathbb R^3$ with smooth boundary, the negative set of a smooth outer level function with nonzero gradient on $\partial\Omega$, contains a closed membrane $\Gamma_t$, the compact nonempty zero set of a smooth time-dependent level function with nonzero gradient on $\Gamma_t$. The membrane separates the intracellular region $\Omega_i(t)$, whose closure lies in $\Omega$ and whose boundary is $\Gamma_t$, from the extracellular region $\Omega_e(t)$, whose boundary is $\Gamma_t\cup\partial\Omega$. A smooth material parametrization, equal to the identity at a reference time in $[a,b]$, carries both regions and the membrane along; $\mathbf w$ is the membrane velocity, $\mathbf n$ the unit normal pointing out of $\Omega_i$, $dm_\Gamma$ the two-dimensional surface measure of $\Gamma_t$ (finite), and $[w]=w|_{\Gamma_i}-w|_{\Gamma_e}$. For $N$ uncharged solutes with concentrations $c_k\ge 0$ lying in an open set on which the entropic free energy density $\omega(c_1,\dots,c_N)$ is smooth (dilute case $\omega=\sum_k k_BTc_k\ln c_k$, for positive concentrations), $\mu_k=\partial\omega/\partial c_k$ and $\pi_w=\omega-\sum_k c_k\,\partial\omega/\partial c_k$. The viscosity $\nu$ and $k_BT$ are positive, and the diffusion coefficients $D_k\ge 0$ may differ between $\Omega_i$ and $\Omega_e$. Concentrations, velocity and pressure extend smoothly across the closure of each region; the passive, active and water fluxes and the elastic force are smooth on the membrane; the densities of $G_S$, $I_p$, $J_p$, $J_a$ and $\mathbf F_{\mathrm{elas}}\cdot\mathbf w$ below are integrable; and $G_S+E_{\mathrm{elas}}$ is continuous on $[a,b]$. For $a<t<b$, in $\Omega_i\cup\Omega_e$,

$$
\partial_tc_k+\nabla\cdot(\mathbf uc_k)=\nabla\cdot\Big(c_k\frac{D_k}{k_BT}\nabla\mu_k\Big),\qquad \nu\Delta\mathbf u-\nabla p=0,\quad\nabla\cdot\mathbf u=0 ,
$$

and on each face of $\Gamma_t$:

- solute conservation $c_k(\mathbf u-\frac{D_k}{k_BT}\nabla\mu_k)\cdot\mathbf n=c_k\,\mathbf w\cdot\mathbf n+j_k+a_k$, with passive fluxes $j_k$ and active (pump) fluxes $a_k$;
- force balance $[\Sigma_m(\mathbf u,p)\mathbf n]=\mathbf F_{\mathrm{elas}}$, where $\Sigma_m=\nu(\nabla\mathbf u+\nabla\mathbf u^\top)-p\mathbf I$, and the elastic energy $E_{\mathrm{elas}}$ of the membrane configuration satisfies $\frac{d}{dt}E_{\mathrm{elas}}=-\int_\Gamma\mathbf F_{\mathrm{elas}}\cdot\mathbf w\,dm_\Gamma$;
- osmotic slip $\mathbf u-\mathbf w=j_w\mathbf n$, with water flux $j_w$; $\widehat{\psi_w}=\pi_w-\mathbf n\cdot\Sigma_m\mathbf n$ on each face.

On $\partial\Omega$ the extracellular solute fluxes have zero normal component and $\mathbf u=0$. For $a\le t\le b$, $[\mu_k]j_k\ge 0$ and $[\widehat{\psi_w}]\,j_w\ge 0$ on $\Gamma_t$.

**Theorem (free energy identity).** For every $a<t<b$,

$$
\frac{d}{dt}\big(G_S+E_{\mathrm{elas}}\big)=-I_p-J_p-J_a,
$$

$$
G_S=\int_{\Omega_i\cup\Omega_e}\omega\,d\mathbf x,\quad I_p=\int_{\Omega_i\cup\Omega_e}\Big(\nu|\nabla\mathbf u|^2+\sum_k c_k\frac{D_k}{k_BT}|\nabla\mu_k|^2\Big)d\mathbf x,
$$

$$
J_p=\int_\Gamma\Big([\widehat{\psi_w}]\,j_w+\sum_k[\mu_k]\,j_k\Big)dm_\Gamma,\quad J_a=\int_\Gamma\sum_k[\mu_k]\,a_k\,dm_\Gamma ,
$$

with $|\nabla\mathbf u|$ the Frobenius norm. Moreover $I_p\ge 0$ and $J_p\ge 0$ for every $t\in[a,b]$, and if $a_k=0$ on $\Gamma_t$ for every $t\in[a,b]$ and every $k$, then $G_S+E_{\mathrm{elas}}$ is nonincreasing on $[a,b]$.

## Expansion

Multiply the solute equation by $\mu_k$, integrate over each subdomain, and use the transport theorem on the moving domains; the boundary terms on $\Gamma$ combine, through the solute flux condition and the slip condition, into the contribution $-\sum_k[\mu_k]\,(j_k+a_k)-[\pi_w]\,j_w$ to $\frac{d}{dt}G_S$ (the source's (2.26)-(2.27), with $[\omega]-\sum_k[\mu_kc_k]=[\pi_w]$). Testing Stokes with $\mathbf u$ gives viscous dissipation and the boundary work $[\Sigma_m\mathbf n]\cdot\mathbf u$; force balance and the hyperelastic identity turn the part along $\partial_t\mathbf X$ into $-\frac{d}{dt}E_{\mathrm{elas}}$, and the slip condition leaves $[\mathbf n\cdot\Sigma_m\mathbf n]j_w$. Adding the two leaves exactly $-[\pi_w]j_w+[\mathbf n\cdot\Sigma_m\mathbf n]j_w=-[\widehat{\psi_w}]j_w$; the requirement that this cancellation work is what forces the definition of $\pi_w$ as minus the Legendre transform of $\omega$. Under zero flow, $[\widehat{\psi_w}]=[p-k_BT\sum_kc_k]$, the van 't Hoff statement that water moves down the difference of mechanical and osmotic pressure.

## Sources

- Y. Mori, C. Liu, R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and its Energetic Structure" (2011), Section 2, Theorem 2.1. <https://doi.org/10.48550/arXiv.1101.5193>
