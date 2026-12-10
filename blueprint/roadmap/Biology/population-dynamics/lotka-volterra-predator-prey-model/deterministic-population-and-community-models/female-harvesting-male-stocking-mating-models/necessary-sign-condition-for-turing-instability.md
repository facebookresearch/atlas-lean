# Necessary sign condition for Turing instability

This page concerns the signs of the self-interaction entries of the reaction Jacobian at a positive homogeneous steady state of the spatial female harvesting–male stocking (FHMS) models. It asks what these signs must be for a diffusion-driven (Turing) instability to occur.

**Model.** The female-harvesting, male-stocking (FHMS) strategy mimics the Trojan Y chromosome biocontrol by removing females and adding males of an invasive species. In dimensionless form, with female and male densities $f,m$, female birth fraction $r\in(0,1)$, mating rate $\alpha$, harvesting rate $h$ and stocking rate $0\le s<1$, the spatial FHMS model is

$$\frac{\partial f}{\partial t}=d_1\Delta f+r\alpha fm(1-f-m)-(1+h)f,\qquad \frac{\partial m}{\partial t}=d_2\Delta m+(1-r)\alpha fm(1-f-m)+(s-1)m .$$

A *weak Allee effect* in females replaces the mating term $fm$ by $f^2m$:

$$\frac{\partial f}{\partial t}=d_1\Delta f+r\alpha f^2m(1-f-m)-(1+h)f,\qquad \frac{\partial m}{\partial t}=d_2\Delta m+(1-r)\alpha f^2m(1-f-m)+(s-1)m .$$

Here $\Delta$ is the Laplacian and $d_1,d_2>0$ are the diffusion coefficients. The equations hold on a bounded domain with Neumann (no-flux) boundary conditions.

**Notation.** A *positive homogeneous steady state* is a constant solution $(f^*,m^*)$ with $f^*,m^*>0$. Its *reaction Jacobian* $J=(J_{ij})$ is the matrix of partial derivatives of the reaction terms (the right-hand sides without diffusion) with respect to $(f,m)$ at $(f^*,m^*)$. Thus $J_{11}$ is the derivative of the female reaction term with respect to $f$, and $J_{22}$ is the derivative of the male reaction term with respect to $m$. A *diffusion-driven instability* (Turing instability) occurs when the steady state is linearly stable in the absence of diffusion and linearly unstable in the presence of diffusion.

**Theorem.** For a diffusion-driven instability of a positive homogeneous steady state with reaction Jacobian $J=(J_{ij})$, a necessary condition is that $J_{11}$ and $J_{22}$ have opposite signs.

## Sources

- Eric Takyi, Joydeb Bhattacharyya, Rana D. Parshad and Matthew A. Beauregard, "Mimicking the TYC strategy: Weak Allee effects, and a nonhyperbolic extinction boundary", arXiv:2006.10115 (2020), Section 4.2, Theorem (Necessary condition for Turing instability), <https://doi.org/10.48550/arXiv.2006.10115>.
