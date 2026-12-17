# SAV Crank–Nicolson and SAV-BDF2 unconditional energy stability

Second-order linear SAV Crank–Nicolson and SAV-BDF2 schemes require only two constant-coefficient linear solves per step and are unconditionally energy-stable for every $\Delta t > 0$, dissipating the modified SAV energy (for Crank–Nicolson) and the two-step BDF2 modified energy (for SAV-BDF2).

Under the SAV setting ($\mathcal{L}$ symmetric nonnegative, $\mathcal{G}$ symmetric positive definite, $E_1(u) + C_0 > 0$), let $\bar{u}^{n+1/2}$ (for Crank–Nicolson) and $\bar{u}^{n+1}$ (for BDF2) be explicit second-order Adams–Bashforth extrapolations (e.g., $\bar{u}^{n+1/2} = \frac{3}{2}u^n - \frac{1}{2}u^{n-1}$ and $\bar{u}^{n+1} = 2 u^n - u^{n-1}$), and set $b^* = E_1'(\bar{u}) / \sqrt{E_1(\bar{u}) + C_0}$.

**(1) Second-order SAV Crank–Nicolson (SAV-CN).** Advancing $(u^n, r^n) \mapsto (u^{n+1}, r^{n+1})$ by

$$
\frac{u^{n+1} - u^n}{\Delta t} = -\mathcal{G} \mu^{n+1/2}, \qquad \mu^{n+1/2} = \mathcal{L}\frac{u^{n+1} + u^n}{2} + \frac{r^{n+1} + r^n}{2} b^{n+1/2}, \qquad r^{n+1} - r^n = \frac{1}{2} \bigl(b^{n+1/2},\, u^{n+1} - u^n\bigr)
$$

is uniquely solvable via two constant-coefficient solves with $I + \frac{\Delta t}{2}\mathcal{G}\mathcal{L}$ and satisfies, for every $\Delta t > 0$,

$$
\widetilde{E}(u^{n+1}, r^{n+1}) - \widetilde{E}(u^n, r^n) = -\Delta t\,\bigl(\mathcal{G}\mu^{n+1/2}, \mu^{n+1/2}\bigr) \le 0.
$$

**(2) Second-order SAV-BDF2.** Advancing $(u^{n-1}, u^n, r^{n-1}, r^n) \mapsto (u^{n+1}, r^{n+1})$ by

$$
\frac{3 u^{n+1} - 4 u^n + u^{n-1}}{2 \Delta t} = -\mathcal{G} \mu^{n+1}, \qquad \mu^{n+1} = \mathcal{L} u^{n+1} + r^{n+1} b^{n+1},
$$

$$
3 r^{n+1} - 4 r^n + r^{n-1} = \frac{1}{2}\bigl(b^{n+1},\, 3 u^{n+1} - 4 u^n + u^{n-1}\bigr)
$$

is uniquely solvable via two constant-coefficient solves with $3 I + 2 \Delta t\,\mathcal{G}\mathcal{L}$ and unconditionally dissipates the two-step modified BDF2 energy

$$
\widetilde{E}_{\mathrm{BDF2}}^{n+1} = \frac{1}{4}\Bigl((u^{n+1}, \mathcal{L} u^{n+1}) + (2 u^{n+1} - u^n, \mathcal{L}(2 u^{n+1} - u^n))\Bigr) + \frac{1}{2}\Bigl((r^{n+1})^2 + (2 r^{n+1} - r^n)^2\Bigr) - C_0,
$$

satisfying, for every $\Delta t > 0$,

$$
\widetilde{E}_{\mathrm{BDF2}}^{n+1} - \widetilde{E}_{\mathrm{BDF2}}^{n} \le -\Delta t\,(\mathcal{G}\mu^{n+1}, \mu^{n+1}) \le 0.
$$

## Depends on

- [SAV-BDF1 unconditional modified energy stability](sav-bdf1-unconditional-energy-stability.md)
- [Crank–Nicolson unconditionally stable for the 1D periodic heat equation](../../../finite-difference-and-finite-volume-methods/stability-of-finite-difference-schemes/crank-nicolson-periodic-1d-heat-stability.md)

## Proof depends on

- [SAV-BDF1 unconditional modified energy stability](sav-bdf1-unconditional-energy-stability.md)

## Sources

- [J. Shen, J. Xu and J. Yang, *A New Class of Efficient and Robust Energy Stable Schemes for Gradient Flows*, SIAM Review 61(3) (2019), 474–506](https://doi.org/10.1137/17m1150153), Section 2.1, Theorems 2.1 and 2.2.
- [J. Shen, J. Xu and J. Yang, *The scalar auxiliary variable (SAV) approach for gradient flows*, J. Comput. Phys. 353 (2018), 407–416](https://doi.org/10.1016/j.jcp.2017.10.021), Section 3, Theorem 3.1.
