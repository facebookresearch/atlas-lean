# FD model: positive global solutions

This page concerns an ordinary differential equation model of bone-cell populations in fibrous dysplasia (FD), a skeletal disorder in which mutant osteoprogenitors flow in from mutant stem cells. It asks under which condition on the occupancy a solution exists for all time and keeps every population strictly positive.

**Model.** Let $t\ge 0$ be time and let $P(t)$, $P_m(t)$, $P_p(t)$ be wild-type, mutant and phenocopying (wild-type cells induced by mutants to behave like them) osteoprogenitors, $C_I(t)$ osteocytes and $C_L(t)$ osteoclasts. These are normalized so that the level at which osteoprogenitors stop proliferating is $1$, with total occupancy $M=P+P_m+P_p+C_I$. A dot denotes the time derivative $d/dt$. The FD model is

$$\dot P=\rho P(1-M)+\tau_s(1-\mu M)-\alpha P-\delta_mPP_m,\qquad \dot P_m=\rho_mP_m(1-M)+\tau_m(1-\mu M),$$

$$\dot P_p=\rho_mP_p(1-M)+\delta_mPP_m,\qquad \dot C_I=\alpha P-\delta C_IC_L,\qquad \dot C_L=\tau_cM-\gamma_cC_L .$$

Here $\rho$ is the proliferation rate of wild-type progenitors and $\rho_m$ the rate of mutant and phenocopying progenitors, in a shared niche of capacity $1$. The inflows $\tau_s,\tau_m$ come from wild-type and mutant stem cells and are damped by the occupancy factor $1-\mu M$, with saturation parameter $\mu$. The rate $\alpha$ is differentiation into osteocytes and $\delta_m$ is the phenocopying rate. The rate $\delta$ measures encounters of osteoclasts with osteocytes that resorb osteocytes, $\tau_c$ is the rate of osteoclast formation and activation in proportion to $M$, and $\gamma_c$ is the osteoclast clearance rate.

**Proposition.** Take positive parameters and positive initial data $(P(0),P_m(0),P_p(0),C_I(0),C_L(0))$, and consider the maximal nonnegative solution of the FD model. Under $1-\mu M>0$ along the solution it is global and positive.

## Expansion

Boundedness follows because the right side of each progenitor equation is a downward parabola in its own variable, with linear and constant coefficients bounded once the occupancy satisfies $\mu M<1$. The osteoclast equation is linear and the osteocyte equation is dissipative.

## Sources

- M. Soloviova, J. C. Beltran Vargas, L. Fernandez de Castro, J. Belmonte-Beitia, "A mathematical model for fibrous dysplasia: The role of the flow of mutant cells", *Bulletin of Mathematical Biology* 86(9) (2024), 108, Proposition 2, <https://doi.org/10.1007/s11538-024-01336-7> (preprint arXiv:2402.07724).
