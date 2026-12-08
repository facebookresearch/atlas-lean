# Scaled two-patch respiratory model: identifiable

This page asks whether the parameters of a two-patch within-host model of respiratory infection can be recovered from noise-free viral loads in both tracts after the unobserved cell populations are rescaled by the virion production rates.

**Model.** Target cells $T_j$, infected cells $I_j$ and virus $V_j$ in the upper ($j=u$) and lower ($j=l$) respiratory tract evolve by

$$\begin{aligned}
\dot T_u&=-\beta_uT_uV_u, & \dot I_u&=\beta_uT_uV_u-\delta_uI_u, & \dot V_u&=p_uI_u-c_uV_u+k_lV_l,\\
\dot T_l&=-\beta_lT_lV_l, & \dot I_l&=\beta_lT_lV_l-\delta_lI_l, & \dot V_l&=p_lI_l-c_l\frac{V_l}{V_l+K}V_l+k_uV_u,
\end{aligned}$$

with infection rates $\beta_j$, infected-cell death rates $\delta_j$, virion production rates $p_j$, linear clearance $c_u$ in the upper tract, saturating clearance with maximum $c_l$ and half-saturation $K$ in the lower tract, and virus transfer rates $k_u$ (upper to lower) and $k_l$ (lower to upper). Only the viral loads $V_u(t)$ and $V_l(t)$ are observed.

**Scaled model.** With $\hat T_j=p_jT_j$ and $\hat I_j=p_jI_j$ the system reads

$$\begin{aligned}
\dot{\hat T}_u&=-\beta_u\hat T_uV_u, & \dot{\hat I}_u&=\beta_u\hat T_uV_u-\delta_u\hat I_u, & \dot V_u&=\hat I_u-c_uV_u+k_lV_l,\\
\dot{\hat T}_l&=-\beta_l\hat T_lV_l, & \dot{\hat I}_l&=\beta_l\hat T_lV_l-\delta_l\hat I_l, & \dot V_l&=\hat I_l-c_l\frac{V_l}{V_l+K}V_l+k_uV_u,
\end{aligned}$$

with parameter vector $p=(\beta_u,\delta_u,c_u,k_u,\beta_l,\delta_l,c_l,K,k_l)$. It is structurally (globally) identifiable from $(V_u,V_l)$ if $V_u(t,p)=V_u(t,q)$ and $V_l(t,p)=V_l(t,q)$ for all $t$ imply $p=q$. With the differential-algebra approach this is checked by requiring that equality of the coefficients of the monic input–output equations (the differential polynomials in $V_u,V_l$ and their derivatives obtained by eliminating the unobserved states) implies equality of parameters.

**Proposition.** After rescaling the unobserved states, $\hat T_j=p_jT_j$, $\hat I_j=p_jI_j$, the model becomes the same system with $p_u=p_l=1$, and this scaled model is globally structurally identifiable from $(V_u,V_l)$.

## Expansion

The unscaled model has a scaling symmetry: for any $\sigma>0$, $(\sigma T_u,\sigma I_u,V_u,\sigma T_l,\sigma I_l,V_l)$ solves the same equations with $p_j$ replaced by $p_j/\sigma$, leaving the observed viral loads unchanged. Fixing the scale removes the symmetry. In practice the scaled model can still be practically non-identifiable from sparse, noisy data, especially without early-infection measurements.

## Sources

- S. M. Ciupe, N. Tuncer, "Identifiability of parameters in mathematical models of SARS-CoV-2 infections in humans", Scientific Reports (2022), Identifiability analysis, Proposition 2, <https://doi.org/10.1038/s41598-022-18683-x>, PMCID PMC9418662.
