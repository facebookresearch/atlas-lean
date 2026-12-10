# Turing instability absent in FHMS without Allee

This page concerns the spatial female harvesting–male stocking (FHMS) model in which mating has no Allee effect. It asks whether diffusion can destabilize one of the model's positive homogeneous steady states, which is the mechanism behind Turing patterns.

**Model.** The female-harvesting, male-stocking (FHMS) strategy mimics the Trojan Y chromosome biocontrol by removing females and adding males of an invasive species. In dimensionless form, with female and male densities $f,m$, female birth fraction $r\in(0,1)$, mating rate $\alpha$, harvesting rate $h$ and stocking rate $0\le s<1$, the spatial FHMS model without an Allee effect is

$$\frac{\partial f}{\partial t}=d_1\Delta f+r\alpha fm(1-f-m)-(1+h)f,\qquad \frac{\partial m}{\partial t}=d_2\Delta m+(1-r)\alpha fm(1-f-m)+(s-1)m .$$

Here $\Delta$ is the Laplacian and $d_1,d_2>0$ are the diffusion coefficients. The equations hold on a bounded domain with Neumann (no-flux) boundary conditions.

**Notation.** A *positive homogeneous steady state* is a constant solution $(f^*,m^*)$ with $f^*,m^*>0$. Its reaction Jacobian $J=(J_{ij})$ is the matrix of partial derivatives of the reaction terms (the right-hand sides without diffusion) with respect to $(f,m)$ at $(f^*,m^*)$. The model *exhibits a Turing instability* when, for some parameters, a positive homogeneous steady state is linearly stable in the absence of diffusion and linearly unstable in the presence of diffusion.

**Lemma.** The spatial FHMS model without an Allee effect never exhibits a Turing instability.

## Expansion

At an interior equilibrium of the model without an Allee effect, the self-interaction entries $J_{11}$ and $J_{22}$ cannot take opposite signs, so the classical activator–inhibitor structure required for Turing instability is absent.

## Sources

- Eric Takyi, Joydeb Bhattacharyya, Rana D. Parshad and Matthew A. Beauregard, "Mimicking the TYC strategy: Weak Allee effects, and a nonhyperbolic extinction boundary", arXiv:2006.10115 (2020), Section 4.2, Lemma (the spatially explicit FHMS system without Allee effect does not exhibit Turing instability), <https://doi.org/10.48550/arXiv.2006.10115>.
