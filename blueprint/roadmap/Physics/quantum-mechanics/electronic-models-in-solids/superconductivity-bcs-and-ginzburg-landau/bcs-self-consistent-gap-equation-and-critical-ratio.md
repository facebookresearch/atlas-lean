# BCS self-consistent gap equation and weak-coupling universal ratio

For constant attractive pairing $\lambda = N(0)V > 0$ within energy cutoff $\hbar\omega_D > 0$, the BCS gap equation admits a unique positive solution $\Delta(T) > 0$ below a unique critical temperature $T_c > 0$, obeying the universal weak-coupling ratio $2\Delta(0)/(k_B T_c) = 2\pi e^{-\gamma} \approx 3.528$.

**Theorem.** Let $\hbar\omega_D > 0$, $k_B > 0$, and dimensionless pairing coupling $\lambda = N(0)V > 0$ (where $N(0) > 0$ is the single-spin normal-state density of states at the Fermi level and $V > 0$ is the attractive pairing potential on $|\xi| \le \hbar\omega_D$). For $T > 0$ and $\Delta \ge 0$, define the BCS gap integral

$$
I(\Delta, T) = \int_0^{\hbar\omega_D} \frac{\tanh\!\big(\sqrt{\xi^2 + \Delta^2}/(2k_B T)\big)}{\sqrt{\xi^2 + \Delta^2}}\,d\xi.
$$

**1. Zero-temperature gap.** At $T = 0$ (where $\tanh(\cdot) = 1$), the self-consistency equation $\lambda\int_0^{\hbar\omega_D} (\xi^2 + \Delta^2)^{-1/2}\,d\xi = 1$ has the unique positive solution

$$
\Delta(0) = \frac{\hbar\omega_D}{\sinh(1/\lambda)} > 0,
$$

which in the weak-coupling limit $\lambda \to 0^+$ satisfies $\Delta(0) = 2\hbar\omega_D e^{-1/\lambda}(1 + O(e^{-2/\lambda}))$.

**2. Existence and uniqueness of $T_c$ and $\Delta(T)$.** Because $T \mapsto I(0, T)$ is continuous, strictly decreasing on $(0, \infty)$, tends to $+\infty$ as $T \to 0^+$, and tends to $0$ as $T \to \infty$, there is a unique critical temperature $T_c > 0$ solving $\lambda I(0, T_c) = 1$. For every $T \ge T_c$, no positive solution $\Delta > 0$ solves $\lambda I(\Delta, T) = 1$; for every $0 < T < T_c$, because $\Delta \mapsto I(\Delta, T)$ is strictly decreasing on $[0, \infty)$ with $\lim_{\Delta\to\infty} I(\Delta, T) = 0$, there exists a unique positive gap $\Delta(T) > 0$ solving $\lambda I(\Delta(T), T) = 1$.

**3. Weak-coupling critical temperature and universal BCS ratio.** Using the asymptotic evaluation (with Euler–Mascheroni constant $\gamma \approx 0.577216$)

$$
\int_0^\Lambda \frac{\tanh x}{x}\,dx = \ln\!\left(\frac{4 e^\gamma \Lambda}{\pi}\right) + O(\Lambda^{-2}) \qquad (\Lambda \to \infty),
$$

the weak-coupling limit $\lambda \to 0^+$ gives

$$
k_B T_c = \frac{2 e^\gamma}{\pi}\hbar\omega_D e^{-1/\lambda}\big(1 + o(1)\big), \qquad \lim_{\lambda \to 0^+} \frac{2\Delta(0)}{k_B T_c} = 2\pi e^{-\gamma} \approx 3.52775.
$$

## Context

Central quantitative prediction of BCS theory: the non-analytic exponential dependence $\Delta(0) \sim e^{-1/(N(0)V)}$ (invisible to finite-order perturbation theory) and the material-independent weak-coupling ratio $2\Delta(0)/(k_B T_c) \approx 3.53$.

## Depends on

- [BCS mean-field pairing Hamiltonian and Bogoliubov quasiparticle dispersion](bcs-mean-field-hamiltonian-and-bogoliubov-dispersion.md)

## Proof depends on

- [BCS mean-field pairing Hamiltonian and Bogoliubov quasiparticle dispersion](bcs-mean-field-hamiltonian-and-bogoliubov-dispersion.md)

## Expansion

At $T = 0$, the integral evaluates to $\operatorname{arsinh}(\hbar\omega_D/\Delta) = 1/\lambda$, inverting directly to $\Delta(0) = \hbar\omega_D/\sinh(1/\lambda)$. For $T > 0$, $u \mapsto \tanh(u)/u$ is strictly decreasing on $(0, \infty)$ (since $\sinh(2u) > 2u$), proving strict monotonicity of $I(\Delta, T)$ in both $\Delta$ and $T$. The asymptotic evaluation of $\int_0^\Lambda \frac{\tanh x}{x}\,dx$ follows from integration by parts and the standard integral

$$
\int_0^\infty \ln(x)\,\operatorname{sech}^2(x)\,dx = \ln\!\left(\frac{\pi}{4e^\gamma}\right).
$$

## Sources

- J. Bardeen, L. N. Cooper and J. R. Schrieffer, "Theory of Superconductivity", *Physical Review* 108, 1175–1204 (1957), Section III, Eqs. (3.27)–(3.30), [doi.org](https://doi.org/10.1103/PhysRev.108.1175).
- M. Tinkham, *Introduction to Superconductivity*, 2nd ed. (McGraw-Hill, 1996; Dover, 2004), Chapter 3, Section 3.6, Eqs. (3.53)–(3.57).
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 34, pp. 740–746.
