# Planar cell-bulk model: linear stability GCEP

This page concerns the linear stability of a steady state of a planar cell-bulk model with $N$ small cells. It asks how the discrete eigenvalues of the linearization are found when the cell radius $\varepsilon$ is small, through a globally coupled eigenvalue problem (GCEP).

**Model.** $N$ small cells $\Omega_{\varepsilon_j}=\{|x-x_j|\le\varepsilon\}$, well separated in $\mathbb R^2$, exchange a signalling molecule with a bulk diffusion field $U(x,t)$:

$$\partial_tU=D\Delta U-\sigma U\quad\text{in }\mathbb R^2\setminus\textstyle\bigcup_j\Omega_{\varepsilon_j},\qquad \varepsilon D\,\partial_nU=d_{1j}U-d_{2j}u_{1j}\ \text{on }\partial\Omega_{\varepsilon_j},$$

coupled to intracellular kinetics $\mathbf u_j\in\mathbb R^m$,

$$\frac{d\mathbf u_j}{dt}=\mathbf F_j(\mathbf u_j)+\frac{\mathbf e_1}{\varepsilon}\int_{\partial\Omega_{\varepsilon_j}}\bigl(d_{1j}U-d_{2j}u_{1j}\bigr)\,dS,$$

so that only the first intracellular species is secreted and absorbed with permeabilities $d_{2j}$ (efflux) and $d_{1j}$ (influx). Here $x_j$ is the centre of cell $j$, $D$ is the bulk diffusivity, $\sigma$ the bulk degradation rate, $\partial_n$ the outer normal derivative pointing into the bulk, $\mathbf u_j=(u_{1j},\dots,u_{mj})^\top$ and $\mathbf e_1=(1,0,\dots,0)^\top$. Let $\nu=-1/\log\varepsilon$, $\gamma_e$ Euler's constant and $K_0$ the modified Bessel function of the second kind of order zero.

**Linearization.** A steady state is a time-independent solution $U_s(x)$, $\mathbf u_{js}$ of the model. The linearization about it comes from substituting $U=U_s(x)+e^{\lambda t}\Phi(x)$ and $\mathbf u_j=\mathbf u_{js}+e^{\lambda t}\boldsymbol\zeta_j$ and keeping the terms linear in $\Phi$ and $\boldsymbol\zeta_j$; a discrete eigenvalue $\lambda$ is a value for which this linear problem has a nontrivial solution. $J_j=D_{\mathbf u_j}\mathbf F_j(\mathbf u_{js})$ is the intracellular Jacobian of cell $j$ at the steady state. Let $P_1=\mathrm{diag}(1/d_{1j})$, $P_2=\mathrm{diag}(d_{2j}/d_{1j})$, $\mathcal K(\lambda)=\mathrm{diag}\bigl(\mathbf e_1^\top(\lambda I-J_j)^{-1}\mathbf e_1\bigr)$, and let $\mathcal G_\lambda$ be the eigenvalue-dependent reduced-wave Green's matrix of the cell configuration, with entries $(\mathcal G_\lambda)_{jk}=\frac1{2\pi}K_0\bigl(\sqrt{(\sigma+\lambda)/D}\,|x_j-x_k|\bigr)$ for $j\ne k$ and $(\mathcal G_\lambda)_{jj}=\frac1{2\pi}\bigl(\log\bigl(2\sqrt{D/(\sigma+\lambda)}\bigr)-\gamma_e\bigr)$.

**Proposition.** As $\varepsilon\to0$, the discrete eigenvalues $\lambda$ of the linearization with $\det(\lambda I-J_j)\ne0$ for every $j$ are the roots of $\det\mathcal M(\lambda)=0$ (eigenvalues with $\det(\lambda I-J_j)=0$ for some $j$ are not covered, since $\mathcal K(\lambda)$ is undefined there), where
$$\mathcal M(\lambda)=I+2\pi\nu\,\mathcal G_\lambda+\nu D\,P_1+2\pi\nu D\,P_2\,\mathcal K(\lambda).$$

## Expansion

In two dimensions a small cell is seen by the bulk as a point source with a logarithmic inner correction, which is why $\nu=-1/\log\varepsilon$ appears (strong localized perturbation theory). Hopf bifurcations of $\det\mathcal M(\lambda)=0$ predict when diffusive coupling triggers synchronized or phase-locked intracellular oscillations (e.g. Sel'kov kinetics).

## Sources

- Merlin Pelz and Michael J. Ward, "Synchronized Memory-Dependent Intracellular Oscillations for a Cell-Bulk ODE-PDE Model in $\mathbb{R}^2$", arXiv:2409.00623 (2024), Section 4, Proposition 3, <https://doi.org/10.48550/arXiv.2409.00623>.
