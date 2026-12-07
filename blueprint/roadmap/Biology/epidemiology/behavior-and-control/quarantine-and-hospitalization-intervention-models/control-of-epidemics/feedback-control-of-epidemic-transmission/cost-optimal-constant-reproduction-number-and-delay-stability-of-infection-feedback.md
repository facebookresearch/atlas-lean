# Cost-optimal constant reproduction number and delay stability of infection-rate feedback

**Setting.** A population of size $N$ is stratified by activity level $r$ (number of contacts) and fragility $p$, with fractions $f_{r,p}$. Infection follows

$$\dot S_{r,p} = -\frac{\sigma}{\rho(t)}\,\widetilde I(t)\,\frac{rS_{r,p}}{\sum_{r',p'}r'Nf_{r',p'}} + \dots, \qquad \dot I_{r,p} = \frac{\sigma}{\rho(t)}\,\widetilde I(t)\,\frac{rS_{r,p}}{\sum_{r',p'}r'Nf_{r',p'}} - \gamma I_{r,p}, \qquad \widetilde I = \sum_{r,p} rI_{r,p},$$

with downstream hospital and ICU compartments; $\rho(t) \ge 1$ is a restriction factor (social distancing divides transmission by $\rho$) with economic cost rate $\mathfrak{C}(\rho)$. While susceptibles are approximately constant, $S_{r,p} \approx Nf_{r,p}$, the activity-weighted infected count obeys

$$\dot{\widetilde I}(t) = \gamma\big(\mathcal{R}^\rho(t) - 1\big)\widetilde I(t), \qquad \mathcal{R}^\rho(t) = \frac{\mathcal{R}_0}{\rho(t)}, \qquad \mathcal{R}_0 = \frac{\sigma}{\gamma}\frac{\mathbb{E}[r^2]}{\mathbb{E}[r]}.$$

**Proposition (cost-optimal restrictions).** Let $\mathfrak{C}$ be increasing and convex on $[1,\infty)$. Among all restriction paths on $[0,t_{\max}]$ reaching a prescribed level $\widetilde I(t_{\max}) = \widetilde I^\star$, total cost $\int_0^{t_{\max}}\mathfrak{C}(\rho(t))\,dt$ is minimized by keeping the effective reproduction number constant,

$$\mathcal{R}^\rho(t) \equiv 1 + \frac{1}{\gamma t_{\max}}\log\frac{\widetilde I^\star}{\widetilde I(0)}.$$

In particular, among strategies that never let $\widetilde I$ exceed its initial value, keeping $\mathcal{R}^\rho \equiv 1$ is cost-optimal.

**Theorem (delayed feedback on new infections).** Suppose restrictions are set by feedback on the observed unrestricted new-infection rate $\lambda_U$ relative to a target $\lambda_C$ (with $S_{r,p} \approx Nf_{r,p}$):

1. *Constant delay $d$:* $\rho(t) = \max\{1, \lambda_U(t-d)/\lambda_C\}$. The controlled system is locally stable if $\gamma d < \pi/2$ and unstable if $\gamma d > \pi/2$; at $\gamma d = \pi/2$ the characteristic equation $z + \gamma e^{-zd} = 0$ has the purely imaginary roots $\pm i\gamma$, so linearization decides neither (the source says unstable otherwise).
2. *Distributed delay with density $\mathfrak{f}_d$ and Laplace transform $\mathfrak{F}_d$:* $\rho(t) = \max\{1, \int\mathfrak{f}_d(\tau)\lambda_U(t-\tau)\,d\tau/\lambda_C\}$. If every root of $z + \gamma\mathfrak{F}_d(z) = 0$ has negative real part, the system is locally stable. For an exponential delay $\mathfrak{f}_d(\tau) = \delta e^{-\delta\tau}$ it is always stable; for a shifted exponential $\mathfrak{f}_d(\tau) = \delta e^{-\delta(\tau-d)}\mathbf{1}_{\tau\ge d}$ there is a critical delay $d^* = f(\delta)/\gamma$, increasing from $1/\gamma$ to $\pi/(2\gamma)$ as $\delta$ goes from $0$ to $\infty$, with local stability for $d < d^*$ and instability for $d > d^*$.

**Hospital-based feedback.** Controlling instead on hospital and ICU occupancies $H, T$ with capacities $\hat H$, $\hat T$: the maximal restriction $\rho_{\max}$ is applied whenever $H(t) > H_{\max}$ (with $H_{\max} \le \hat H$) or $T(t) > T_{\max}$ (with $T_{\max} \le \hat T$), and otherwise $\rho = \max(\rho_H(H), \rho_T(T))$, where (Assumption 1) $\rho_H \in C^1[0,H_{\max}]$, $\rho_T \in C^1[0,T_{\max}]$, $\rho_H(0) = \rho_T(0) = 1$, $\rho_H(H_{\max}) = \rho_T(T_{\max}) = \rho_{\max}$, $\inf_{(0,H_{\max})}\rho_H' > 0$ and $\inf_{(0,T_{\max})}\rho_T' > 0$. With $S_{r,p} \approx Nf_{r,p}$, equilibria have $\rho = \mathcal{R}_0$ and stationary occupancies $H^* = \frac{\gamma}{\phi}\widetilde I^*\frac{\mathbb{E}[r\,p^{IH}]}{\mathbb{E}[r^2]}$, $T^* = \frac{\gamma}{\tau}\widetilde I^*\frac{\mathbb{E}[r\,p^{IH}p^{HT}]}{\mathbb{E}[r^2]}$, with $\widetilde I^* = \min\big\{\rho_H^{-1}(\mathcal R_0)\frac{\phi\,\mathbb{E}[r^2]}{\gamma\,\mathbb{E}[r\,p^{IH}]},\ \rho_T^{-1}(\mathcal R_0)\frac{\tau\,\mathbb{E}[r^2]}{\gamma\,\mathbb{E}[r\,p^{IH}p^{HT}]}\big\}$. If the equilibrium is interior, $0 < H^* < H_{\max}$ and $0 < T^* < T_{\max}$ (as assumed in the proof of the source's Theorem 3), it is locally stable if $\rho_H(H^*) > \rho_T(T^*)$, or if $\rho_T(T^*) > \rho_H(H^*)$ and $\phi + \tau > T^*\rho_T'(T^*)\gamma/\mathcal{R}_0$.

## Remarks

The source's Theorem 3 states local stability if "$\rho_T(T^*) \ge \rho_H(H^*)$ and $\phi + \tau \ge \frac{T^*\dot\rho_T(T^*)\gamma}{\mathcal{R}_0}$" (Section V, Theorem 3), while its proof treats the case $\rho_T(T^*) > \rho_H(H^*)$ and notes that at equality in its (15) (arXiv v2) the characteristic equation has purely imaginary roots $s = i\omega$, $\omega = \sqrt{\tau\phi}$; its linearization does not decide these boundary cases, see the Expansion.

Its Corollary 3 states that "the system is (locally) stable if $d < d^*$, otherwise the system is unstable" (Section IV, Corollary 3), while its proof (Additional proofs) finds $d^*$ by setting $b = 0$ in its (28), where the poles $z = b + i\omega$ lie on the imaginary axis, and obtains $\omega^{*}$ and $d^{*} = \arcsin(\omega^*/\gamma)/\omega^*$ from its (29); its linearization does not decide $d = d^*$, see the Expansion.

## Expansion

Solving the linear equation gives $\widetilde I(t_{\max}) = \widetilde I(0)\exp\big(\gamma\int_0^{t_{\max}}(\mathcal{R}^\rho - 1)\big)$, so the target fixes the time average of $\mathcal{R}^\rho$. Since $\rho = \mathcal{R}_0/\mathcal{R}^\rho$, the cost is $\int\chi(\mathcal{R}^\rho)$ with $\chi = \mathfrak{C}\circ(\mathcal{R}_0/\cdot)$ convex, and Jensen's inequality makes the constant path optimal. Linearizing the delayed feedback around the equilibrium where $\lambda_U = \lambda_C\rho$ gives the characteristic equation $z + \gamma e^{-zd} = 0$ (or $z + \gamma\mathfrak{F}_d(z) = 0$), whose roots cross the imaginary axis when $\gamma d = \pi/2$; infection-rate data are noisy and reported late, which is why delay-induced oscillations are a practical risk, whereas hospital data are cleaner but lag further behind infections.

Derived here, not stated in the source: in the hospital-based feedback with $\rho_T(T^*) > \rho_H(H^*)$, the linearization's characteristic polynomial is $s(s + \phi)(s + \tau) + K$ with $K = T^*\rho_T'(T^*)\gamma\tau\phi/\mathcal{R}_0$. When $\phi + \tau = T^*\rho_T'(T^*)\gamma/\mathcal{R}_0$, $K = (\phi + \tau)\phi\tau$ and the polynomial factors as $(s + \phi + \tau)(s^2 + \phi\tau)$, with roots $-(\phi + \tau)$ and $\pm i\sqrt{\phi\tau}$, so the linearization decides neither stability nor instability. At $\rho_T(T^*) = \rho_H(H^*)$ the restriction $\max(\rho_H(H), \rho_T(T))$ is not differentiable at the equilibrium, and neither case of the proof's linearization applies.

Derived here, not stated in the source: for the shifted exponential, $\mathfrak{F}_d(z) = \delta e^{-zd}/(z+\delta)$, and so $z = \pm i\omega^*$ solve $z + \gamma\mathfrak{F}_d(z) = 0$ at $d = d^*$; the linearization then has a pair of purely imaginary roots and decides neither stability nor instability.

## Sources

- Franco Galante, Chiara Ravazzi, Michele Garetto and Emilio Leonardi, "Planning interventions in a controlled pandemic: the COVID-19 case", arXiv:2207.03280 (v2, 2023), Section 2 (base model), Section 4 (cost-minimizing proposition and corollary, stability theorems with constant and distributed delay, exponential and shifted-exponential corollaries), Section 5 (stationary solutions and stability of hospital-based control) and its Additional proofs (Corollaries 2 and 3), <https://doi.org/10.48550/arXiv.2207.03280>. Published version: IEEE Transactions on Network Science and Engineering 11 (2024) 2314–2331, <https://doi.org/10.1109/tnse.2023.3343807>.
