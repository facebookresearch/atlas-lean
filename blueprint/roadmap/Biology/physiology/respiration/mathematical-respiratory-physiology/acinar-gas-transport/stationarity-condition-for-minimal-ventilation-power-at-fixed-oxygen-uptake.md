# Stationarity condition for minimal ventilation power at fixed oxygen uptake

For sinusoidal ventilation with tracheal velocity $u_0(t) = A \sin(2\pi t/T)$, amplitude $A > 0$ and period $T > 0$, tracheal
area $S_0 > 0$, airway resistance $R > 0$ and compliance $C > 0$, let the mechanical power of breathing be

$$\mathcal P(A, T) = \frac{A^2 S_0^2\, T}{2\pi^2 C}\Bigl(1 + \frac{\pi^2 R C}{T}\Bigr),$$

the sum of the elastic power $A^2 S_0^2 T/(2\pi^2 C)$, elastic energy being supplied during inspiration and released
during expiration, and the viscous power $R A^2 S_0^2/2$, the cycle average of $R\,u_0^2 S_0^2$. Suppose that the
oxygen-uptake constraint of the
[transport model](convection-diffusion-model-of-oxygen-and-carbon-dioxide-transport-in-a-symmetric-lung-tree.md) defines
the amplitude as a differentiable function $A(T) > 0$ of the period on an open interval. Then

$$\frac{d}{dT}\,\mathcal P\bigl(A(T), T\bigr) = A(T)\, R\, S_0^2\; G(T), \qquad G(T) = A'(T)\Bigl(1 + \frac{T}{\pi^2 R C}\Bigr) + \frac{A(T)}{2\pi^2 R C},$$

so the constrained critical periods are the zeros of $G$, and they depend on $R$ and $C$ only through the product $RC$.

## Depends on

- [Convection-diffusion model of oxygen and carbon dioxide transport in a symmetric lung tree](convection-diffusion-model-of-oxygen-and-carbon-dioxide-transport-in-a-symmetric-lung-tree.md),
  for the oxygen-uptake constraint defining $A(T)$

## Proof depends on

## Sources

- F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a Model of the Human Lung", *Frontiers in Physiology* 10 (2019), 488, <https://doi.org/10.3389/fphys.2019.00488>; open-access full text of the published article (PubMed Central JATS with MathML) read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC6498951/>, Section 2.6 (viscous and elastic powers, Equation (5) for the total power, the constraint $f_{O_2}(A, T) = F$ giving $T \mapsto A(T)$, the derivative $\partial\mathcal P/\partial T$ and the function $G$, and the remark that only $RC$ matters). The source writes the viscous power as $(1/T)\int_0^{T/2} R u_0^2 S_0^2\, ds = R A^2 S_0^2/2$; the integral over the half cycle equals $R A^2 S_0^2/4$, whereas the value $R A^2 S_0^2/2$ is the average over the whole cycle. The whole-cycle value is settled by Equation (5), by the derivative and $G$, and by the stated viscous share of about 17% at $T \approx 5$ s with $\pi^2 R C \approx 1$, all of which use $R A^2 S_0^2/2$. The existence and differentiability of $A(T)$ are assumptions here; the source computes $A(T)$ numerically and reports it positive and decreasing.
