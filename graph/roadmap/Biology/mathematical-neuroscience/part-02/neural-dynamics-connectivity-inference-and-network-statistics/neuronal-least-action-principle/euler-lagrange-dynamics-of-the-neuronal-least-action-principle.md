# Euler–Lagrange dynamics of the neuronal least-action principle

**Setting.** Network neurons $i \in N$ have somatic voltages $u_i(t)$, input weights $W = (W_{\mathrm{in}}, W_{\mathrm{net}})$ and transfer function $\rho$; $\bar r_j = \rho(u_j)$ is the low-pass filtered (time constant $\tau$) rate of neuron $j$ (inputs included). The somato-dendritic mismatch error is $\bar e_i = u_i - \sum_jW_{ij}\bar r_j$, with mismatch energy $E^M_i = \tfrac12\bar e_i^2$. Output neurons $o \in O$ receive targets $u^*_o(t)$ with cost $C_o = \tfrac12(u^*_o - u_o)^2$. The **Lagrangian** with nudging strength $\beta \ge 0$ is

$$L = \frac12\sum_{i\in N}\Big(u_i - \sum_j W_{ij}\bar r_j\Big)^2 + \frac\beta2\sum_{o\in O}(u^*_o - u_o)^2.$$

The **prospective coordinates** are the discounted future voltages $\tilde u(t) = \frac1\tau\int_t^\infty u(t')e^{-(t'-t)/\tau}dt'$, so that $u = \tilde u - \tau\dot{\tilde u}$, and the **action** is $A = \int_{t_1}^{t_2}L[\tilde u(t),\dot{\tilde u}(t)]\,dt$.

**Theorem (least-action dynamics).** Assume $\tau > 0$ and $\beta \ge 0$, that $\rho$, the input voltages, the targets, every $u_i$ and every $\tilde u_i$ are twice continuously differentiable, and that the integrals defining $\tilde u$ exist. Suppose the action is stationary under every coordinate variation $\tilde u_i + \varepsilon h$, for all $t_1 < t_2$ and all infinitely differentiable $h$ of compact support inside $(t_1, t_2)$. Then, for each $i$, the Euler–Lagrange equation $\partial L/\partial\tilde u_i - \frac{d}{dt}\partial L/\partial\dot{\tilde u}_i = 0$ holds on every $(t_1, t_2)$. Here $\partial L/\partial\tilde u_i = \partial L/\partial u_i$ and $\partial L/\partial\dot{\tilde u}_i = -\tau\,\partial L/\partial u_i$, so the equation is equivalent to $\big(1 + \tau\frac{d}{dt}\big)\partial L/\partial u_i = 0$. Moreover $\partial L/\partial u_i = \bar e_i - \bar r'_i\,(W_{\mathrm{net}}^{\mathsf T}\bar e)_i - \beta\,\bar e^*_i$, and for all $t_0, t$ we have $\partial L/\partial u_i(t) = \partial L/\partial u_i(t_0)\,e^{-(t-t_0)/\tau}$, which tends to $0$ as $t \to \infty$.

The voltage equation $\tau\dot u = -u + Wr + e$ and the moving equilibrium $u = W\bar r(u) + \bar e$ hold at every time, with prospective rates $r = \rho(u) + \tau\dot\rho(u)$, prospective errors $e = \bar e + \tau\dot{\bar e}$, and target error $\bar e^*_o = u^*_o - u_o$ on outputs and $\bar e^*_i = 0$ elsewhere. The error equation $\bar e = \bar r'_{\mathrm{net}}\odot W_{\mathrm{net}}^{\mathsf T}\bar e + \beta\,\bar e^*$ holds up to the transient $\partial L/\partial u(t_0)\,e^{-(t-t_0)/\tau}$. If $e^{t/\tau}\,\partial L/\partial u_i(t) \to 0$ as $t \to -\infty$ for every $i$ (initialization at $t_0 = -\infty$), then $\partial L/\partial u = 0$ for all $t$, and the error equation holds exactly.

Suppose instead that each of $u_i$, $\rho(u_i)$, $\rho(u_{\mathrm{in},j})$ and $\bar e_i$ satisfies, for every $t$, integrability of $f(s)e^{-(t-s)/\tau}$ and $f'(s)e^{-(t-s)/\tau}$ on $(-\infty, t]$, and $e^{t/\tau} f(t) \to 0$ as $t \to -\infty$. Then the low-pass filter $\bar x(t) = \frac1\tau\int_{-\infty}^t x(t')e^{-(t-t')/\tau}dt'$ inverts the look-ahead on them. It maps $\rho(u_i) + \tau\frac{d}{dt}\rho(u_i)$ to $\rho(u_i)$, $\rho(u_{\mathrm{in},j}) + \tau\frac{d}{dt}\rho(u_{\mathrm{in},j})$ to $\rho(u_{\mathrm{in},j})$, $\bar e_i + \tau\dot{\bar e}_i$ to $\bar e_i$, and $(Wr + e)_i$ to $u_i$.

## Expansion

Since $u = \tilde u - \tau\dot{\tilde u}$, the Euler–Lagrange operator becomes $\big(1 + \tau\frac{d}{dt}\big)\frac{\partial}{\partial u_i}$, a look-ahead gradient; its kernel consists of the functions $c_i e^{-(t-t_0)/\tau}$, so $\partial L/\partial u_i = 0$ along the trajectory exactly when $t_0 = -\infty$ (and approximately after the transient has decayed), and this condition is the error equation. No acceleration term appears because the second derivative of $\tilde u$ is absorbed. The prospective rate is the inverse low-pass filter of $\rho(u)$, which is why a step change in one layer's voltage propagates to the next layer within an infinitesimal time and the input–output map $u_o = F_W(\bar r_{\mathrm{in}}, \bar e^*_o)$ is instantaneous regardless of depth. The error equation has the form of backpropagation through the transposed network weights.

Statement prerequisites:

- [Euler–Lagrange equation](../../../../../Analysis/convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/euler-lagrange-equation.md)

## Remarks

The source's claims beyond the statement above. Senn et al., Methods, "Euler-Lagrange equations as inverse low-pass filters", after Eq. (20): solving the differential Equation 20 shows that every trajectory satisfying the Euler-Lagrange equations drives a certain quantity to zero with characteristic time scale τ, and, the initialisation being required at a particular point, the source concludes what the rt-DeEP Theorem requires. (Read in the PMC copy, PMC11661794, whose formulas do not render in a form that can be checked character by character; the formulas of that passage are not reproduced here.)

## Sources

- W. Senn, D. Dold, A. F. Kungl, B. Ellenberger, J. Jordan, Y. Bengio, J. Sacramento, M. A. Petrovici, "A neuronal least-action principle for real-time learning in cortical circuits", eLife 12 (2024) RP89674, Results, Eqs (1)–(7b), and Methods (Euler–Lagrange equations as inverse low-pass filters; deriving the network dynamics), <https://doi.org/10.7554/eLife.89674>, PMCID PMC11661794.
