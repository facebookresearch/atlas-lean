# Carbonate-buffered air–sea CO2 equilibration timescale

Linearizing air–sea $\mathrm{CO_2}$ exchange for a well-mixed surface layer of depth $L$ at fixed alkalinity gives exponential relaxation with time constant $\tau=(L/k_w)\,\mathrm{DIC}/(R[\mathrm{CO_2^{\ast}}])$; in the carbonate-alkalinity model this is strictly longer than the inert-gas time $L/k_w$, because there $0<d[\mathrm{CO_2^{\ast}}]/d\,\mathrm{DIC}<1$.

Consider a surface mixed layer of fixed depth $L>0$, well mixed and isolated from the deeper ocean, from biology and from lateral transport, with fixed temperature, salinity and alkalinity $A$, and let $C(t)>0$ be its DIC in $\mathrm{mol\,m^{-3}}$. The atmosphere is a fixed reservoir with $\mathrm{CO_2}$ partial pressure $p_a>0$. The sea-to-air flux per unit area, positive upward, is

$$
F=k_w\bigl(c_\ast(C)-K_0p_a\bigr),
$$

with gas transfer velocity $k_w>0$ (in $\mathrm{m\,s^{-1}}$), solubility $K_0>0$ (in $\mathrm{mol\,m^{-3}}$ per unit pressure) and $c_\ast(C)$ the equilibrium concentration $[\mathrm{CO_2^{\ast}}]$ in the layer at DIC $C$ and alkalinity $A$, a $C^1$ function of $C$; mass balance gives $L\,\dot C=-F$. Let $C_e>0$ be an equilibrium, $c_\ast(C_e)=K_0p_a$, at which the Revelle factor $R=C_e\,c_\ast'(C_e)/c_\ast(C_e)$ is positive.

**Theorem.** (1) The linearization of $L\,\dot C=-F$ at $C_e$ is $\dot\delta=-\delta/\tau$ for $\delta=C-C_e$, with

$$
\tau=\frac{L}{k_w}\cdot\frac{C_e}{R\,c_\ast(C_e)}=\frac{L}{k_w}\cdot\frac{1}{c_\ast'(C_e)}>0,
$$

so the linearized deviation is $\delta(t)=\delta(0)e^{-t/\tau}$ and $C_e$ is a locally exponentially stable equilibrium of the nonlinear balance. (2) For a gas that does not react with seawater, $c_\ast(C)=C$ and $\tau_{\mathrm{inert}}=L/k_w$; in general the ratio is $\tau/\tau_{\mathrm{inert}}=1/c_\ast'(C_e)$, which exceeds 1 if and only if $c_\ast'(C_e)<1$, so $R>0$ alone guarantees stability but not slower equilibration. (3) In the exact carbonate-alkalinity model, $c_\ast'=[\mathrm{CO_2^{\ast}}]/\gamma_{\mathrm{DIC}}$ with $\gamma_{\mathrm{DIC}}>[\mathrm{CO_2^{\ast}}]>0$, so $0<c_\ast'(C_e)<1$ and $\tau>\tau_{\mathrm{inert}}$ strictly.

For example, $L=50$ m and $k_w=2$ m per day give $\tau_{\mathrm{inert}}=25$ days, and an enhancement factor $\mathrm{DIC}/(R[\mathrm{CO_2^{\ast}}])$ of 10 gives $\tau=250$ days. For present-day surface seawater, DIC exceeds $[\mathrm{CO_2^{\ast}}]$ by a factor of roughly 100 to 200 and $R$ is roughly 8 to 15, so the enhancement factor lies roughly between 7 and 25.

## Depends on

- [Revelle buffer factor at fixed alkalinity](../../carbon-cycle-feedbacks-and-impulse-response/revelle-buffer-factor-from-alkalinity.md)
- [Egleston carbonate buffer factors and the fixed-bicarbonate minimum magnitude of the saturation-state buffer factor](egleston-seawater-buffer-factors.md)

## Proof depends on

- [Egleston carbonate buffer factors and the fixed-bicarbonate minimum magnitude of the saturation-state buffer factor](egleston-seawater-buffer-factors.md)

## Expansion

By the definition of $R$, $c_\ast(C)=c_\ast(C_e)+c_\ast'(C_e)\,\delta+o(\delta)$ with $c_\ast'(C_e)=R\,c_\ast(C_e)/C_e$, so $F=k_w\,c_\ast'(C_e)\,\delta+o(\delta)$ and $\dot\delta=-\delta/\tau+o(\delta)$. The linear coefficient $-1/\tau$ is negative, so the linearization principle for scalar $C^1$ equations gives local exponential stability. For item 3, the Egleston buffer factor is $\gamma_{\mathrm{DIC}}=(\partial\ln c_0/\partial\,\mathrm{DIC})_A^{-1}$, so $c_\ast'=c_0/\gamma_{\mathrm{DIC}}$, and its closed form $\gamma_{\mathrm{DIC}}=c_0+c_1c_2/(c_1+4c_2)$ exceeds $c_0$. The closed two-compartment [air–water equation](../../../../Chemistry/solutions-and-aqueous-equilibria/air-water-gas-exchange/air-water-difference-ode.md) with a finite atmosphere is background; here the atmosphere is a fixed reservoir.

## Sources

- J. L. Sarmiento and N. Gruber, Ocean Biogeochemical Dynamics, Princeton University Press (2006), Section 8.3
- R. E. Zeebe and D. Wolf-Gladrow, CO2 in Seawater: Equilibrium, Kinetics, Isotopes, Elsevier (2001), Sections 1.5.2 and 1.6.3, [DOI:10.1016/S0422-9894(01)80002-7](https://doi.org/10.1016/S0422-9894%2801%2980002-7)
