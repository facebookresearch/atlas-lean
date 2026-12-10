# Spatial RAD models keep ODE identifiability

This page compares what the noise-free observation of a partially observed linear model can determine with and without spatial structure, that is, with and without advection and diffusion terms.

**Setting.** A linear reaction–advection–diffusion (RAD) model has $m$ species densities $u_1, \dots, u_m$ on an interval, each with its own diffusion and advection coefficients and linear reaction terms coupling the species, and only a linear combination (for instance the total density) is observed. A parameter, or parameter combination, is *structurally identifiable* if it is determined by the noise-free observation for generic initial conditions. The differential-algebra approach eliminates the unobserved states to obtain an *input–output equation*, a polynomial relation among partial derivatives of the observed output, whose coefficients are the identifiable combinations. The *spatially homogeneous model* is the ordinary differential equation (ODE) obtained from the RAD model without advection and diffusion. A *spatially heterogeneous model* corresponding to it has the same linear reaction terms together with linear advection and/or diffusion terms.

**Theorem.** The identifiable parameter combinations of a linear spatially homogeneous model (the ODE obtained without advection and diffusion) form a subset of the identifiable combinations of every corresponding spatially heterogeneous model with linear advection and/or diffusion and general unknown initial conditions. Adding spatial structure never loses identifiability.

## Expansion

Setting all spatial derivatives of the output to zero in the input–output equation recovers the input–output equation of the homogeneous ODE, so its coefficients remain identifiable. The extra spatial terms can only add identifiable combinations.

## Sources

- A. P. Browning, M. Tască, C. Falcó, R. E. Baker, "Structural identifiability analysis of linear reaction-advection-diffusion processes in mathematical biology", *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 480(2286) (2024), 20230911, Corollary 1 (Section 2.4, Generic linear systems), <https://doi.org/10.1098/rspa.2023.0911> (preprint arXiv:2309.15326).
