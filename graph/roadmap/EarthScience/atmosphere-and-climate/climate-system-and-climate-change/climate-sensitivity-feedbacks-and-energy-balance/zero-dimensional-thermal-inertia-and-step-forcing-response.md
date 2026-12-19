# Zero-dimensional climate response to linear ramp forcing and asymptotic warming lag

Under a linear forcing ramp, the mixed-layer energy balance with heat capacity and linear radiative damping has an explicit solution: the warming equals the instantaneous equilibrium response evaluated a time $\tau(1 - e^{-t/\tau})$ earlier, so it trails equilibrium by a lag that grows to exactly heat capacity over feedback.

Let $C > 0$ be the effective heat capacity per unit area of the climate system ($\mathrm{J\,m^{-2}\,K^{-1}}$) and $\lambda > 0$ the climate feedback (damping) parameter ($\mathrm{W\,m^{-2}\,K^{-1}}$); in the sign convention of the [equilibrium climate sensitivity](../../radiative-convective-equilibrium/equilibrium-climate-sensitivity-and-feedback-gain.md) page, $\lambda$ equals minus the total feedback parameter. Write $\tau = C/\lambda > 0$. For a continuous forcing $F : [0, \infty) \to \mathbb{R}$ consider

$$
C\,\frac{d\Delta T}{dt} = F(t) - \lambda\,\Delta T(t), \qquad \Delta T(0) = 0 .
$$

By variation of constants this problem has the unique solution $\Delta T(t) = C^{-1}\int_0^t e^{-(t - s)/\tau}F(s)\,ds$; for constant forcing it is the [explicit relaxation solution](../../two-box-climate-response/scalar-relaxation.md) with initial value $0$.

**Theorem (ramp forcing).** Let $F(t) = \dot{F}\,t$ with $\dot{F} \in \mathbb{R}$, and let $\ell(s) = \dot{F}s/\lambda$ for all real $s$ be the instantaneous equilibrium response extended linearly to negative arguments. Then, for every $t \ge 0$,

$$
\Delta T(t) = \frac{\dot{F}}{\lambda}\Bigl(t - \tau\bigl(1 - e^{-t/\tau}\bigr)\Bigr) = \ell\bigl(t - \delta(t)\bigr), \qquad \delta(t) = \tau\bigl(1 - e^{-t/\tau}\bigr).
$$

The equivalent lag $\delta$ increases strictly from $\delta(0) = 0$ to $\delta(t) \to \tau$ as $t \to \infty$, and the warming deficit is $\ell(t) - \Delta T(t) = \dot{F}\delta(t)/\lambda$, which for $\dot{F} > 0$ increases strictly to the constant $\dot{F}\tau/\lambda = \dot{F}C/\lambda^2$. So the warming is asymptotically the equilibrium response delayed by exactly $\tau$, but at every finite time the lag is shorter; for example $\Delta T(\tau) = \dot{F}\tau/(e\lambda)$.

Proof sketch: differentiating, $C\,\Delta T' = C\dot{F}\lambda^{-1}(1 - e^{-t/\tau}) = \dot{F}\tau(1 - e^{-t/\tau})$, and $\lambda\Delta T = \dot{F}t - \dot{F}\tau(1 - e^{-t/\tau})$, so $C\Delta T' + \lambda\Delta T = \dot{F}t$ with $\Delta T(0) = 0$; uniqueness holds for linear equations with constant coefficients. Since $\ell$ is linear, $\ell(t - \delta) = \dot{F}(t - \delta)/\lambda$, and $\delta' = e^{-t/\tau} > 0$.

Assumptions: a single well-mixed reservoir (no deep-ocean exchange), constant $C$ and $\lambda$, a linear radiative response, and $F$ the effective radiative forcing. A ramp is the idealized forcing of carbon dioxide rising by a constant percentage per year, since forcing is logarithmic in concentration.

## Depends on

- [Explicit relaxation solution of the one-box energy balance](../../two-box-climate-response/scalar-relaxation.md)
- [Equilibrium climate sensitivity and the feedback gain](../../radiative-convective-equilibrium/equilibrium-climate-sensitivity-and-feedback-gain.md)

## Proof depends on

None.

## Sources

- G. R. North and K.-Y. Kim, Energy Balance Climate Models, Wiley-VCH (2017), Chapter 3, [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844)
- O. Geoffroy, D. Saint-Martin, D. J. L. Olivié, A. Voldoire, G. Bellon, and S. Tytéca, Transient Climate Response in a Two-Layer Energy-Balance Model. Part I: Analytical Solution and Parameter Calibration Using CMIP5 AOGCM Experiments, J. Climate 26 (2013), 1841–1857, Section 2b, [DOI:10.1175/JCLI-D-12-00195.1](https://doi.org/10.1175/JCLI-D-12-00195.1)
