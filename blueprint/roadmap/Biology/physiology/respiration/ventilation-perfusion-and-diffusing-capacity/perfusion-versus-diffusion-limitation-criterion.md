# Perfusion-versus-diffusion limitation criterion

In the linear-solubility alveolar–capillary diffusion model, end-capillary equilibration is governed solely by the dimensionless conductance ratio $D_L / (\beta \dot{Q})$, separating perfusion-limited from diffusion-limited pulmonary gas uptake.

**Theorem (Piiper–Scheid equilibration law).** Consider the linear-solubility specialization ($C = \beta P$, $\beta > 0$) of the [Fick alveolar–capillary diffusion model](fick-alveolar-capillary-diffusion-model.md) with $\dot{Q} > 0$, $D_L > 0$, and $P_A > P_{\bar{v}} \ge 0$. Define the dimensionless diffusion–perfusion conductance ratio $Y = D_L / (\beta \dot{Q}) > 0$.

**1. (Exact axial equilibration.)** The unique solution on $[0, 1]$ is

$$P(x) = P_A - (P_A - P_{\bar{v}})\,e^{-Y x},$$

so the fractional end-capillary disequilibrium equals $(P_A - P(1)) / (P_A - P_{\bar{v}}) = e^{-Y}$ and total gas uptake rate is

$$\dot{M} = \dot{Q}\,\beta\,\bigl(P(1) - P_{\bar{v}}\bigr) = \beta\,\dot{Q}\,(P_A - P_{\bar{v}})\bigl(1 - e^{-Y}\bigr).$$

**2. (Limiting regimes.)** For fixed $P_A - P_{\bar{v}} > 0$: as $Y \to \infty$, $\dot{M} / (\beta \dot{Q}(P_A - P_{\bar{v}})) \to 1$ (**perfusion-limited uptake**, proportional to $\dot{Q}$); as $Y \to 0^+$, $\dot{M} / (D_L(P_A - P_{\bar{v}})) = (1 - e^{-Y})/Y \to 1$ (**diffusion-limited uptake**, proportional to $D_L$).

**Proof sketch.** Applying [Duhamel's formula](../../../../Analysis/ordinary-differential-equations/duhamel-variation-of-constants.md) to $d(P_A - P)/dx = -Y(P_A - P)$ on $[0, 1]$ yields $P_A - P(x) = (P_A - P_{\bar{v}}) e^{-Y x}$, giving $P(1) - P_{\bar{v}} = (P_A - P_{\bar{v}})(1 - e^{-Y})$ and $\dot{M} = \beta \dot{Q}(P(1) - P_{\bar{v}})$. The limits $1 - e^{-Y} \to 1$ as $Y \to \infty$ and $(1 - e^{-Y})/Y \to 1$ as $Y \to 0^+$ follow directly from the exponential function and its derivative at $0$.

## Expansion

Statement prerequisites:

- [Fick alveolar–capillary diffusion model](fick-alveolar-capillary-diffusion-model.md)

Proof prerequisites:

- [Fick alveolar–capillary diffusion model](fick-alveolar-capillary-diffusion-model.md)
- [Duhamel's formula (variation of constants)](../../../../Analysis/ordinary-differential-equations/duhamel-variation-of-constants.md)

## Sources

- J. Piiper and P. Scheid, "Model for capillary-alveolar equilibration with special reference to $\mathrm{O}_2$ uptake in hypoxia", *Respiration Physiology* 46(3) (1981), 193–208, Section 2 ($D/(\dot{Q}\beta)$ equilibration index), <https://doi.org/10.1016/0034-5687(81)90121-3>.
- J. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer (2009), Chapter 14, <https://doi.org/10.1007/978-0-387-79388-7>.
