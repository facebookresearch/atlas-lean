# Healthy bone model: unique stable equilibrium

This page concerns the steady states of an ordinary differential equation model of healthy bone, which couples osteoprogenitors, osteocytes and osteoclasts. It asks how many nonnegative equilibria the model has when differentiation outpaces self-renewal, and whether they are stable.

**Model.** Let $t\ge 0$ be time and let $P(t)$ be wild-type osteoprogenitors, $C_I(t)$ osteocytes and $C_L(t)$ osteoclasts. These are normalized so that the level at which osteoprogenitors stop proliferating is $1$, with total occupancy $M=P+C_I$. A dot denotes the time derivative $d/dt$. The healthy bone model, which the fibrous dysplasia model gives when mutant and phenocopying progenitors are set to zero, is

$$\dot P=\rho P(1-M)+\tau_s(1-\mu M)-\alpha P,\qquad \dot C_I=\alpha P-\delta C_IC_L,\qquad \dot C_L=\tau_cM-\gamma_cC_L .$$

Here $\rho$ is the proliferation rate of progenitors in a niche of capacity $1$. The inflow $\tau_s$ comes from stem cells and is damped by the occupancy factor $1-\mu M$, with saturation parameter $\mu$. The rate $\alpha$ is differentiation into osteocytes. The rate $\delta$ measures encounters of osteoclasts with osteocytes that resorb osteocytes, $\tau_c$ is the rate of osteoclast formation and activation in proportion to $M$, and $\gamma_c$ is the osteoclast clearance rate. An equilibrium is a constant solution $(P,C_I,C_L)$.

**Proposition.** Let all parameters be positive. If $\rho<\alpha$, the healthy bone model has a unique nonnegative equilibrium, and it is uniformly asymptotically stable.

## Expansion

In the healthy model, $\rho<\alpha$ means differentiation outpaces self-renewal. Progenitors are therefore maintained by the regulated inflow, and the osteocyte–osteoclast loop settles at a unique balance.

## Sources

- M. Soloviova, J. C. Beltran Vargas, L. Fernandez de Castro, J. Belmonte-Beitia, "A mathematical model for fibrous dysplasia: The role of the flow of mutant cells", *Bulletin of Mathematical Biology* 86(9) (2024), 108, Proposition 5, <https://doi.org/10.1007/s11538-024-01336-7> (preprint arXiv:2402.07724).
