# Turing instability in FHMS with weak Allee

This page concerns the spatial female harvesting–male stocking (FHMS) model with a weak Allee effect in females. It asks whether diffusion can destabilize one of the model's positive homogeneous steady states, which is the mechanism behind Turing patterns.

**Model.** The female-harvesting, male-stocking (FHMS) strategy mimics the Trojan Y chromosome biocontrol by removing females and adding males of an invasive species. In dimensionless form, with female and male densities $f,m$, female birth fraction $r\in(0,1)$, mating rate $\alpha$, harvesting rate $h$ and stocking rate $0\le s<1$, a *weak Allee effect* in females replaces the mating term $fm$ of the FHMS model by $f^2m$. The spatial model with the weak Allee effect is

$$\frac{\partial f}{\partial t}=d_1\Delta f+r\alpha f^2m(1-f-m)-(1+h)f,\qquad \frac{\partial m}{\partial t}=d_2\Delta m+(1-r)\alpha f^2m(1-f-m)+(s-1)m .$$

Here $\Delta$ is the Laplacian and $d_1,d_2>0$ are the diffusion coefficients. The equations hold on a bounded domain with Neumann (no-flux) boundary conditions.

**Notation.** A *positive homogeneous steady state* is a constant solution $(f^*,m^*)$ with $f^*,m^*>0$. The model *exhibits a Turing instability* when a positive homogeneous steady state is linearly stable in the absence of diffusion and linearly unstable in the presence of diffusion.

**Theorem.** Turing instability is possible with the weak Allee effect: the model with the weak Allee effect does for suitable parameters $r,\alpha,h,s,d_1,d_2$ exhibit a Turing instability.

## Expansion

With mating term $f^2m$, female density reinforces its own growth, which allows the opposite-sign pattern of self-interactions, and sufficiently unequal diffusivities can then destabilize the homogeneous state.

## Sources

- Eric Takyi, Joydeb Bhattacharyya, Rana D. Parshad and Matthew A. Beauregard, "Mimicking the TYC strategy: Weak Allee effects, and a nonhyperbolic extinction boundary", arXiv:2006.10115 (2020), Section 4.2, Theorem (the spatially explicit FHMS system with weak Allee effect exhibits Turing instability), <https://doi.org/10.48550/arXiv.2006.10115>.
