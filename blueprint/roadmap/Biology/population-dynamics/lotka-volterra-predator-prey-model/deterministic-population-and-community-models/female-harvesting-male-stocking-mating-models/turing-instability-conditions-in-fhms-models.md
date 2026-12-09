# Turing instability conditions in FHMS models

This page concerns diffusion-driven (Turing) instability of a positive homogeneous steady state in the spatial female harvesting–male stocking (FHMS) models. It asks which conditions on the reaction Jacobian and the diffusion coefficients guarantee that a steady state that is stable without diffusion is destabilized by diffusion.

**Model.** The female-harvesting, male-stocking (FHMS) strategy mimics the Trojan Y chromosome biocontrol by removing females and adding males of an invasive species. In dimensionless form, with female and male densities $f,m$, female birth fraction $r\in(0,1)$, mating rate $\alpha$, harvesting rate $h$ and stocking rate $0\le s<1$, the spatial FHMS model is

$$\frac{\partial f}{\partial t}=d_1\Delta f+r\alpha fm(1-f-m)-(1+h)f,\qquad \frac{\partial m}{\partial t}=d_2\Delta m+(1-r)\alpha fm(1-f-m)+(s-1)m .$$

A *weak Allee effect* in females replaces the mating term $fm$ by $f^2m$:

$$\frac{\partial f}{\partial t}=d_1\Delta f+r\alpha f^2m(1-f-m)-(1+h)f,\qquad \frac{\partial m}{\partial t}=d_2\Delta m+(1-r)\alpha f^2m(1-f-m)+(s-1)m .$$

Here $\Delta$ is the Laplacian and $d_1,d_2>0$ are the diffusion coefficients of females and males. The equations carry Neumann (no-flux) boundary conditions.

**Notation.** A *positive homogeneous steady state* is a constant solution $(f^*,m^*)$ with $f^*,m^*>0$, that is, a positive equilibrium of the reaction terms (the right-hand sides without diffusion). Its *reaction Jacobian* $J=(J_{ij})$ is the matrix of partial derivatives of the reaction terms with respect to $(f,m)$ at $(f^*,m^*)$, and $\det J=J_{11}J_{22}-J_{12}J_{21}$. The steady state is *linearly stable in the absence of diffusion* when both eigenvalues of $J$ have negative real part. Write $D=\mathrm{diag}(d_1,d_2)$; a perturbation with wavenumber $k$ grows at the linear level when $J-k^2D$ has an eigenvalue with positive real part.

**Theorem.** For a positive homogeneous steady state with reaction Jacobian $J=(J_{ij})$ and diffusion coefficients $d_1,d_2$, if the four inequalities $J_{11}+J_{22}<0$, $\det J>0$, $d_2J_{11}+d_1J_{22}>0$ and $(d_2J_{11}+d_1J_{22})^2>4d_1d_2\det J$ hold, then the steady state is linearly stable in the absence of diffusion, and for some $k^2>0$ the matrix $J-k^2D$ has an eigenvalue with positive real part, so that in the presence of diffusion the steady state is linearly unstable to perturbations of that wavenumber.

## Sources

- Eric Takyi, Joydeb Bhattacharyya, Rana D. Parshad and Matthew A. Beauregard, "Mimicking the TYC strategy: Weak Allee effects, and a nonhyperbolic extinction boundary", arXiv:2006.10115 (2020), Section 4.2, Theorem (Turing instability condition), <https://doi.org/10.48550/arXiv.2006.10115>.
