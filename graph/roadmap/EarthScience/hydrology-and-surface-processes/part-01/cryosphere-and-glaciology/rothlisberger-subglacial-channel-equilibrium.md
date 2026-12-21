# Röthlisberger Subglacial Channel Equilibrium

A steady subglacial channel whose walls are melted by part of the heat dissipated in the flowing water, and closed by creep of the overlying ice, has a unique size and effective pressure for each discharge, and its effective pressure increases with discharge.

Let a channel of cross-sectional area $S>0$ carry water discharge $Q>0$ under hydraulic potential gradient $\Psi>0$. Let $\rho_i$ be the ice density, $L$ the latent heat of fusion, $A>0$ the Glen rate factor, $n\geq1$ the flow exponent and $N$ the effective pressure, which is ice overburden minus water pressure. Assume $N>0$: the overburden exceeds the water pressure, the closure regime in which Nye's creep-closure rate applies. Let $\eta_m\in(0,1]$ be the fraction of the dissipated heat $Q\Psi$ that melts the channel walls; the rest keeps the water at the pressure-melting point. Röthlisberger takes $\eta_m \approx 0.684$, where $\rho_w$ is the water density, $c_w$ its specific heat capacity and $c_t$ the lowering of the pressure-melting point per unit pressure. In a steady state the wall-melting rate balances the creep-closure rate of a cylindrical channel in Glen-law ice:

$$\frac{\eta_mQ\Psi}{\rho_iL}=2A\left(\frac{N}{n}\right)^nS.$$

Turbulent flow obeys a resistance law with constants $k>0$ and $\alpha>1$; the Manning friction law used by Röthlisberger gives $\alpha=4/3$:

$$Q=kS^{\alpha}\Psi^{1/2}.$$

Then for every $Q>0$ and $\Psi>0$ there is exactly one steady state with $N>0$, given by

$$S_*=\left(\frac{Q}{k\Psi^{1/2}}\right)^{1/\alpha},\qquad N_*=\left(\frac{n^n\eta_mk^{1/\alpha}}{2A\rho_iL}\right)^{1/n}Q^{\frac{\alpha-1}{n\alpha}}\Psi^{\frac{2\alpha+1}{2n\alpha}}.$$

In particular $\partial N_*/\partial Q>0$: in equilibrium, the effective pressure increases with discharge.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Röthlisberger, Water pressure in intra- and subglacial channels, *Journal of Glaciology* 11 (1972), no. 62, pp. 177-203, [DOI:10.3189/s0022143000022188](https://doi.org/10.3189/s0022143000022188), equations (3)-(8), p. 179: the steady balance of wall melting against creep closure, with the melting fraction $0.684$ in equation (3) and Nye's closure rate in equation (6), and the resulting relation between water pressure and discharge, for the steady balance, the steady state and the monotonicity of $N_*$.
- J. F. Nye, The flow law of ice from measurements in glacier tunnels, laboratory experiments and the Jungfraufirn borehole experiment, *Proceedings of the Royal Society A* 219 (1953), no. 1139, pp. 477-489, [DOI:10.1098/rspa.1953.0161](https://doi.org/10.1098/rspa.1953.0161), at the analysis of the closure of a cylindrical tunnel in ice obeying a power flow law, for the creep-closure term $2A(N/n)^nS$ (not read; unverified).
