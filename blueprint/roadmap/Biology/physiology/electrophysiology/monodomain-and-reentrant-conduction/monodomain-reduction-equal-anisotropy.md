# Monodomain reduction under equal anisotropy ratio

When the extracellular conductivity tensor is a constant positive scalar multiple of the intracellular conductivity tensor, the cardiac bidomain system decouples so that the transmembrane potential satisfies a single scalar reaction–diffusion PDE.

**Theorem.** Let $\Omega \subset \mathbb{R}^3$ be a bounded connected open domain with $C^2$ boundary and outer unit normal $\eta$, and let $(u_i, u_e)$ be a smooth (or weak) solution of the [bidomain equations](../tissue-models/bidomain-model.md) on $Q_T = (0, T) \times \Omega$ with transmembrane potential $v = u_i - u_e$, $c_m > 0$, common stimulus $I_{\mathrm{app}}(t, x)$, and uniformly elliptic intracellular conductivity $M_i(t, x)$ ($M_i(t, x)\xi \cdot \xi \ge C_M |\xi|^2$, $C_M > 0$):

$$c_m\,\partial_t v - \operatorname{div}(M_i \nabla u_i) + h(t, x, v) = I_{\mathrm{app}}, \qquad c_m\,\partial_t v + \operatorname{div}(M_e \nabla u_e) + h(t, x, v) = I_{\mathrm{app}}.$$

Assume the **equal anisotropy ratio** condition: there exists a constant $\lambda > 0$ such that $M_e(t, x) = \lambda M_i(t, x)$ on $Q_T$, and define the harmonic-mean effective conductivity

$$M_{\mathrm{eff}}(t, x) = \frac{\lambda}{1 + \lambda}\,M_i(t, x) = \bigl(M_i(t, x)^{-1} + M_e(t, x)^{-1}\bigr)^{-1}.$$

**1. (Insulated Neumann boundary case.)** Under homogeneous Neumann boundary conditions $(M_j \nabla u_j) \cdot \eta = 0$ on $(0, T) \times \partial\Omega$ ($j \in \{i, e\}$), $u_i + \lambda u_e$ is spatially constant on $\Omega$ for each $t \in (0, T)$, and $v$ satisfies the scalar parabolic **monodomain equation**

$$c_m\,\partial_t v - \operatorname{div}\bigl(M_{\mathrm{eff}}\,\nabla v\bigr) + h(t, x, v) = I_{\mathrm{app}} \qquad \text{in } Q_T,$$

with homogeneous Neumann boundary condition $(M_{\mathrm{eff}} \nabla v) \cdot \eta = 0$ on $(0, T) \times \partial\Omega$.

**2. (Homogeneous Dirichlet boundary case.)** Under homogeneous Dirichlet conditions $u_i = u_e = 0$ on $(0, T) \times \partial\Omega$ (as in the linked [bidomain model](../tissue-models/bidomain-model.md)), $u_i + \lambda u_e = 0$ on $Q_T$, and $v$ satisfies the same monodomain PDE with $v = 0$ on $(0, T) \times \partial\Omega$.

**Proof sketch.** Subtracting the second bidomain equation from the first eliminates $c_m \partial_t v$, $h$, and $I_{\mathrm{app}}$ and yields $-\operatorname{div}(M_i \nabla u_i + M_e \nabla u_e) = 0$. Substituting $M_e = \lambda M_i$ gives $\operatorname{div}(M_i \nabla w) = 0$ in $\Omega$ for $w = u_i + \lambda u_e$. Under Neumann conditions, $(M_i \nabla w) \cdot \eta = 0$ on $\partial\Omega$; testing against $w$ gives $\int_\Omega M_i \nabla w \cdot \nabla w\,dx = 0$, so uniform ellipticity and connectedness force $\nabla w = 0$, i.e. $w(t, x) = k(t)$ spatially constant. Hence $\nabla u_e = -\lambda^{-1} \nabla u_i$, so $\nabla v = (1 + \lambda^{-1})\nabla u_i$, i.e. $\nabla u_i = \frac{\lambda}{1 + \lambda} \nabla v$, giving $M_i \nabla u_i = M_{\mathrm{eff}} \nabla v$ and proving (1). Under Dirichlet conditions $w = 0$ on $\partial\Omega$, the same energy integral forces $w = 0$ identically, giving $u_i = \frac{\lambda}{1 + \lambda} v$ and proving (2).

## Depends on

- [Bidomain model of cardiac tissue](../tissue-models/bidomain-model.md)

## Proof depends on

- [Bidomain model of cardiac tissue](../tissue-models/bidomain-model.md)

## Sources

- P. Colli Franzone, L. F. Pavarino, and S. Scacchi, *Mathematical Cardiac Electrophysiology*, MS&A 13, Springer (2014), Chapter 2 (equal anisotropy ratio and monodomain reduction), <https://doi.org/10.1007/978-3-319-04801-7>.
- J. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer (2009), Chapter 12 (bidomain and monodomain equations), <https://doi.org/10.1007/978-0-387-79388-7>.
