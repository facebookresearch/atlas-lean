# Newns–Anderson Chemisorption Model Exact Adsorbate Green's Function

For an adsorbate level coupled to a noninteracting substrate, the adsorbate Green's function is exactly $1/(z-\varepsilon_a-\Sigma(z))$; the self-energy's boundary value is the Hilbert transform $\Lambda$ minus $i$ times the chemisorption function $\Delta$, so the adsorbate density of states is a broadened resonance.

Let $\mathcal{H}_s$ be a complex Hilbert space, $H_s$ a bounded self-adjoint operator on $\mathcal{H}_s$ (the substrate), $v\in\mathcal{H}_s$ the coupling vector and $\varepsilon_a\in\mathbb{R}$ the adsorbate level. On $\mathcal{H}=\mathbb{C}\oplus\mathcal{H}_s$ define the bounded self-adjoint operator

$$
H(c,\phi)=\big(\varepsilon_a c+\langle v,\phi\rangle,\; c\,v+H_s\phi\big),
$$

and let $a=(1,0)$ be the adsorbate orbital. Let $\mu_v$ be the spectral measure of $H_s$ at $v$, a finite positive Borel measure of total mass $\|v\|^2$; if $H_s$ has an orthonormal eigenbasis $|k\rangle$ with energies $\varepsilon_k$ and $V_k=\langle k|v\rangle$, then $\mu_v=\sum_k|V_k|^2\delta_{\varepsilon_k}$. For $\mathrm{Im}\,z\neq0$ put

$$
\Sigma(z)=\int_{\mathbb{R}}\frac{d\mu_v(\varepsilon)}{z-\varepsilon},\qquad G_{aa}(z)=\langle a,(z-H)^{-1}a\rangle,
$$

and let $\rho_a$ be the spectral measure of $H$ at $a$.

**(i) Exact Green's function.** For every $z$ with $\mathrm{Im}\,z\neq0$ one has $z-\varepsilon_a-\Sigma(z)\neq0$ and $G_{aa}(z)=\big[z-\varepsilon_a-\Sigma(z)\big]^{-1}$.

**(ii) Resonance.** Suppose that on an open interval $I$ the measure $\mu_v$ is absolutely continuous with density $\Delta/\pi$, where $\Delta$ is Hölder continuous on $I$. Then for $E\in I$ one has $\lim_{\eta\to0^+}\Sigma(E+i\eta)=\Lambda(E)-i\Delta(E)$, where $\Lambda(E)=\mathrm{P}\int_{\mathbb{R}}d\mu_v(\varepsilon)/(E-\varepsilon)$ is the principal-value (Hilbert) transform. If moreover $\Delta>0$ on $I$, then $\rho_a$ is absolutely continuous on $I$ with density

$$
\rho_a(E)=\frac{1}{\pi}\,\frac{\Delta(E)}{\big(E-\varepsilon_a-\Lambda(E)\big)^2+\Delta(E)^2}.
$$

**(iii) Split-off states.** For real $E\notin\mathrm{supp}\,\mu_v$, $\Sigma(E)$ is real and smooth, and $\rho_a$ has an atom at $E$ if and only if $E-\varepsilon_a-\Sigma(E)=0$, with weight

$$
\rho_a(\{E\})=\Big[1+\int_{\mathbb{R}}\frac{d\mu_v(\varepsilon)}{(E-\varepsilon)^2}\Big]^{-1}\in(0,1].
$$

**(iv) Wide-band limit.** For $\Delta_0>0$ and $W>0$ let $d\mu_v=(\Delta_0/\pi)\mathbf{1}_{[-W,W]}(\varepsilon)\,d\varepsilon$. Then for each fixed real $E$, $\Lambda(E)\to0$ as $W\to\infty$ and $\rho_a(E)$ converges to the Lorentzian $\pi^{-1}\Delta_0/\big((E-\varepsilon_a)^2+\Delta_0^2\big)$ of half-width $\Delta_0$ centered at $\varepsilon_a$.

## Context

This is the basic one-electron picture of chemisorption: coupling to the substrate shifts the adsorbate level by $\Lambda$ and broadens it by $\Delta$, and strong coupling to a narrow band splits off bonding and antibonding states. Anderson's impurity Hamiltonian in the Hartree–Fock approximation reduces to exactly this form, which Newns applied to hydrogen chemisorption.

## Depends on

None.

## Proof depends on

None.

## Expansion

Writing $z-H$ in block form, the $(a,a)$ entry of its inverse is the inverse of the Schur complement $z-\varepsilon_a-\langle v,(z-H_s)^{-1}v\rangle$, and the spectral theorem gives $\langle v,(z-H_s)^{-1}v\rangle=\Sigma(z)$; since $\mathrm{Im}\,\Sigma(z)$ has sign opposite to $\mathrm{Im}\,z$, the complement never vanishes. The boundary values in (ii) follow from the Sokhotski–Plemelj formula for Cauchy transforms of measures with locally Hölder densities, and the density of $\rho_a$ from Stone's formula $\rho_a(E)=-\pi^{-1}\mathrm{Im}\,G_{aa}(E+i0)$. For (iii), the atom weight is $\lim_{\eta\to0^+}i\eta\,G_{aa}(E+i\eta)=1/(1-\Sigma'(E))$ with $\Sigma'(E)=-\int d\mu_v/(E-\varepsilon)^2$, and (iv) is the explicit computation $\Lambda(E)=(\Delta_0/\pi)\ln|(E+W)/(E-W)|$. The prerequisites are spectral measures of self-adjoint operators, Borel (Herglotz) transforms, the Plemelj–Privalov theorem, Stone's formula, and the Aronszajn–Donoghue theory of rank-one perturbations.

## Sources

- [D. M. Newns, Self-consistent model of hydrogen chemisorption, Phys. Rev. 178 (1969) 1123–1135](https://doi.org/10.1103/PhysRev.178.1123)
- [P. W. Anderson, Localized magnetic states in metals, Phys. Rev. 124 (1961) 41–53](https://doi.org/10.1103/PhysRev.124.41)
