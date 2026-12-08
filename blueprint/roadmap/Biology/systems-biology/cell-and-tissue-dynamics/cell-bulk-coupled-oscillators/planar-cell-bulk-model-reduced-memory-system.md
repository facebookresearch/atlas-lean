# Planar cell-bulk model: reduced memory system

This page concerns $N$ small cells in the plane that exchange a signalling molecule with a bulk diffusion field. It asks which simpler system describes the intracellular kinetics and the bulk field when the cell radius $\varepsilon$ is small.

**Model.** $N$ small cells $\Omega_{\varepsilon_j}=\{|x-x_j|\le\varepsilon\}$, well separated in $\mathbb R^2$ (the distances $|x_j-x_k|$, $j\ne k$, are of order one), exchange a signalling molecule with a bulk diffusion field $U(x,t)$:

$$\partial_tU=D\Delta U-\sigma U\quad\text{in }\mathbb R^2\setminus\textstyle\bigcup_j\Omega_{\varepsilon_j},\qquad U(x,0)=0,\qquad \varepsilon D\,\partial_nU=d_{1j}U-d_{2j}u_{1j}\ \text{on }\partial\Omega_{\varepsilon_j},$$

coupled to intracellular kinetics $\mathbf u_j\in\mathbb R^m$,

$$\frac{d\mathbf u_j}{dt}=\mathbf F_j(\mathbf u_j)+\frac{\mathbf e_1}{\varepsilon}\int_{\partial\Omega_{\varepsilon_j}}\bigl(d_{1j}U-d_{2j}u_{1j}\bigr)\,dS,$$

so that only the first intracellular species is secreted and absorbed with permeabilities $d_{2j}$ (efflux) and $d_{1j}$ (influx). Here $x_j$ is the centre of cell $j$, $D>0$ is the bulk diffusivity, $\sigma>0$ is the bulk degradation rate, $\partial_n$ is the outer normal derivative pointing into the bulk, $\mathbf u_j=(u_{1j},\dots,u_{mj})^\top$ are the intracellular species of cell $j$ with reaction kinetics $\mathbf F_j$, and $\mathbf e_1=(1,0,\dots,0)^\top$. Let $\nu=-1/\log\varepsilon$, $E_1(z)=\int_z^\infty s^{-1}e^{-s}\,ds$ the exponential integral and $\gamma_e$ Euler's constant. The source strength $B_j(t)$ of cell $j$ is the flux $\varepsilon^{-1}\int_{\partial\Omega_{\varepsilon_j}}(d_{1j}U-d_{2j}u_{1j})\,dS$, and $B_j'$ is its time derivative.

**Proposition.** As $\varepsilon\to0$, for $t\gg O(\varepsilon^2)$ the model is approximated by
$$\frac{d\mathbf u_j}{dt}=\mathbf F_j(\mathbf u_j)+\mathbf e_1B_j(t),$$
$$\int_0^tB_j'(\tau)E_1\bigl(\sigma(t-\tau)\bigr)d\tau=\eta_jB_j(t)+\gamma_ju_{1j}(t)+\sum_{k\ne j}\int_0^t\frac{B_k(\tau)e^{-\sigma(t-\tau)}}{t-\tau}e^{-|x_j-x_k|^2/(4D(t-\tau))}d\tau,$$
with $\eta_j=2\bigl(\frac1\nu+\frac D{d_{1j}}+\log(2\sqrt{D/\sigma})-\gamma_e\bigr)$ and $\gamma_j=4\pi Dd_{2j}/d_{1j}$. The bulk field is $U(x,t)\sim-\frac1{4\pi D}\sum_j\int_0^t\frac{B_j(\tau)e^{-\sigma(t-\tau)}}{t-\tau}e^{-|x-x_j|^2/(4D(t-\tau))}d\tau$, a superposition of heat-kernel sources of strength $B_j$.

## Expansion

In two dimensions a small cell is seen by the bulk as a point source with a logarithmic inner correction, which is why $\nu=-1/\log\varepsilon$ appears (strong localized perturbation theory). Matching the time-dependent inner and outer solutions turns the bulk PDE into the history-dependent (memory) integral equations for the source strengths $B_j$. The memory integrals are evaluated fast with a sum-of-exponentials approximation.

## Sources

- Merlin Pelz and Michael J. Ward, "Synchronized Memory-Dependent Intracellular Oscillations for a Cell-Bulk ODE-PDE Model in $\mathbb{R}^2$", arXiv:2409.00623 (2024), Section 3, Proposition 1, <https://doi.org/10.48550/arXiv.2409.00623>.
