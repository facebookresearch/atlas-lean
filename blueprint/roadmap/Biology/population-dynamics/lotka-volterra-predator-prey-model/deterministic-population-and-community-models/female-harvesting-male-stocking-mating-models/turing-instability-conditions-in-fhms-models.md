# Turing instability conditions in FHMS models

This page concerns diffusion-driven (Turing) instability of a positive homogeneous steady state in the spatial female harvesting–male stocking (FHMS) models. It asks which conditions on the reaction Jacobian and the diffusion coefficients characterize a steady state that is stable without diffusion being destabilized by diffusion.

**Model.** The female-harvesting, male-stocking (FHMS) strategy mimics the Trojan Y chromosome biocontrol by removing females and adding males of an invasive species. In dimensionless form, with female and male densities $f,m$, female birth fraction $r\in(0,1)$, mating rate $\alpha$, harvesting rate $h$ and stocking rate $0\le s<1$, the spatial FHMS model is

$$\frac{\partial f}{\partial t}=d_1\Delta f+r\alpha fm(1-f-m)-(1+h)f,\qquad \frac{\partial m}{\partial t}=d_2\Delta m+(1-r)\alpha fm(1-f-m)+(s-1)m .$$

A *weak Allee effect* in females replaces the mating term $fm$ by $f^2m$:

$$\frac{\partial f}{\partial t}=d_1\Delta f+r\alpha f^2m(1-f-m)-(1+h)f,\qquad \frac{\partial m}{\partial t}=d_2\Delta m+(1-r)\alpha f^2m(1-f-m)+(s-1)m .$$

Here $\Delta$ is the Laplacian and $d_1,d_2>0$ are the diffusion coefficients of females and males. The equations hold on a bounded domain with Neumann (no-flux) boundary conditions.

**Notation.** A *positive homogeneous steady state* is a constant solution $(f^*,m^*)$ with $f^*,m^*>0$, that is, a positive equilibrium of the reaction terms (the right-hand sides without diffusion). Its *reaction Jacobian* $J=(J_{ij})$ is the matrix of partial derivatives of the reaction terms with respect to $(f,m)$ at $(f^*,m^*)$, and $\det J=J_{11}J_{22}-J_{12}J_{21}$. The steady state is *linearly stable in the absence of diffusion* when both eigenvalues of $J$ have negative real part. Write $D=\mathrm{diag}(d_1,d_2)$; a perturbation with wavenumber $k$ grows at the linear level when $J-k^2D$ has an eigenvalue with positive real part, and a *band of wavenumbers $k^2$ is unstable* when this holds for all $k^2$ in a nonempty open interval of $(0,\infty)$. The steady state undergoes *diffusion-driven instability* when it is linearly stable in the absence of diffusion and linearly unstable in the presence of diffusion.

**Theorem.** For a positive homogeneous steady state with reaction Jacobian $J=(J_{ij})$, the four inequalities $J_{11}+J_{22}<0$, $\det J>0$, $d_2J_{11}+d_1J_{22}>0$ and $(d_2J_{11}+d_1J_{22})^2>4d_1d_2\det J$ are necessary for diffusion-driven instability; they hold if and only if the steady state is linearly stable in the absence of diffusion and some band of wavenumbers $k^2>0$ is unstable, and on the bounded domain with Neumann conditions diffusion-driven instability occurs if and only if, in addition, a Neumann eigenvalue of $-\Delta$ lies in that band (the source states the four inequalities as sufficient).

## Sources

- Eric Takyi, Joydeb Bhattacharyya, Rana D. Parshad and Matthew A. Beauregard, "Mimicking the TYC strategy: Weak Allee effects, and a nonhyperbolic extinction boundary", arXiv:2006.10115 (2020), Section 4.2, Theorem (Turing instability condition), <https://doi.org/10.48550/arXiv.2006.10115>.
