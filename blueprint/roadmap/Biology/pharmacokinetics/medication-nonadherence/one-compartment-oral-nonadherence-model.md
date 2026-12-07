# One-compartment oral nonadherence model

A one-compartment linear pharmacokinetic model with first-order oral absorption and elimination under a stationary Markov adherence process defines the drug concentration trajectory, its large-time pullback representation, and dimensionless regimen statistics relative to the perfect-adherence average.

**Pharmacokinetic model.** Fix dose size $D > 0$, bioavailability $F \in (0, 1]$, distribution volume $V > 0$, dosing interval $\tau > 0$, and distinct positive absorption and elimination rates $k_a > 0$, $k_e > 0$ with $k_a \neq k_e$. Define the concentration scale and per-interval decay factors

$$
\kappa = \frac{DF}{V}\frac{k_a}{k_a - k_e}, \qquad \alpha = e^{-k_e \tau} \in (0, 1), \qquad \beta = e^{-k_a \tau} \in (0, 1).
$$

Under impulsive oral input $I(t) = DF \sum_{n \ge 0} \delta_{\mathrm{dirac}}(t - n\tau) f_n$ in the two-ODE system $\frac{dg}{dt} = -k_a g + I(t)$ and $\frac{dc}{dt} = k_a \frac{g}{V} - k_e c$, the drug concentration for $t \ge 0$ with $N(t) = \lfloor t / \tau \rfloor$ is

$$
c(t) = \kappa \sum_{n=0}^{N(t)} \Big(e^{-k_e(t - n\tau)} - e^{-k_a(t - n\tau)}\Big) f_n.
$$

Under **perfect adherence** ($f_n \equiv 1$), denote the concentration by $c^{\mathrm{perf}}(t)$, its long-time periodic profile on $t \in [0, \tau]$ by

$$
C^{\mathrm{perf}}(t) = \kappa\left(\frac{\alpha^{t/\tau}}{1 - \alpha} - \frac{\beta^{t/\tau}}{1 - \beta}\right),
$$

and its long-time average concentration by

$$
C_0 = \lim_{T \to \infty} \frac{1}{T} \int_0^T c^{\mathrm{perf}}(t)\,dt = \frac{DF}{V k_e \tau}.
$$

**Markov adherence chain and dosing protocols.** Let $\{\xi_n\}_{n \in \mathbb{Z}}$ be a bi-infinite sequence of $\{0, 1\}$-valued Bernoulli random variables ($\xi_n = 1$ if the $n$th dose is taken; $\xi_n = 0$ if missed). Fix an integer memory $m \ge 0$ and define the history window $X_n = (\xi_{n-m}, \dots, \xi_n) \in \{0, 1\}^{m+1}$. Assume $\{X_n\}_{n \in \mathbb{Z}}$ is a stationary, irreducible, time-homogeneous Markov chain on $\{0, 1\}^{m+1}$ with transition matrix $P \in \mathbb{R}^{2^{m+1} \times 2^{m+1}}$ and stationary distribution $\pi$ ($P^\top \pi = \pi$). In the **i.i.d. adherence** case ($\xi_n \sim \mathrm{Bernoulli}(p)$ i.i.d. with $p \in (0, 1)$), $\pi(x) = p^{s(x)}(1 - p)^{m + 1 - s(x)}$ where $s(x) = \sum_{j=-m}^0 x_j$, and $P(x, y) = p$ if $y_0 = 1$, $1 - p$ if $y_0 = 0$ whenever $(x_{-m+1}, \dots, x_0) = (y_{-m}, \dots, y_{-1})$, and $0$ otherwise.

A **dosing protocol** is a nonnegative function $f : \{0, 1\}^{m+1} \to [0, \infty)$, with dose multiplier $f_n = f(X_n)$. The two main protocols are:

- *single dose* ($m = 0$): $f_n^{\mathrm{single}} = 0$ if $\xi_n = 0$ and $1$ if $\xi_n = 1$;
- *double dose* ($m = 1$): $f_n^{\mathrm{double}} = 0$ if $\xi_n = 0$, $1$ if $\xi_n = \xi_{n-1} = 1$, and $2$ if $\xi_n = 1, \xi_{n-1} = 0$.

**Pullback perpetuities and dimensionless statistics.** Define the two-sided pullback series

$$
A = \sum_{n=0}^\infty \alpha^n f(X_{-n}), \qquad B = \sum_{n=0}^\infty \beta^n f(X_{-n}),
$$

and for $t \in [0, \tau]$ define $C(t) = \kappa\big(\alpha^{t/\tau} A - \beta^{t/\tau} B\big)$ and $\mathrm{AUC} = \int_0^\tau C(t)\,dt$. Relative to $C_0$, define the **relative mean** $\mu$, the **relative root-mean-square error** $\varepsilon$, and the **maximum relative overshoot** $\theta$:

$$
\mu = \frac{1}{C_0}\lim_{T \to \infty}\frac{1}{T}\int_0^T c(t)\,dt, \qquad \varepsilon = \frac{1}{C_0}\sqrt{\lim_{T \to \infty}\frac{1}{T}\int_0^T \big(c(t) - C_0\big)^2\,dt},
$$

$$
\theta = \frac{1}{C_0}\left(\sup_{t \ge 0,\,\xi} c(t) - C_0\right),
$$

where $\sup_{t \ge 0, \xi}$ ranges over $t \ge 0$ and all deterministic sequences $\xi \in \{0, 1\}^{\mathbb{Z}}$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The model allows either $k_a > k_e$ ($\kappa > 0$) or flip-flop kinetics $k_a < k_e$ ($\kappa < 0$); in both cases $\kappa(e^{-k_e s} - e^{-k_a s}) \ge 0$ for $s \ge 0$, and the dimensionless statistics $\mu, \varepsilon, \theta$ are symmetric in $(\alpha, \beta)$ (equivalently, in $(k_e, k_a)$).

## Related topics

- [Large-time drug concentration under random nonadherence](large-time-drug-concentration-under-random-nonadherence.md) proves distributional and ergodic convergence to $C(t)$.
- [First and second moments of oral nonadherence concentration](first-and-second-moments-of-oral-nonadherence-concentration.md) computes exact first and second moments of $A$, $B$, and $C(t)$.
- [Mean and error of single- and double-dose oral regimens](mean-and-error-of-single-and-double-dose-oral-regimens.md) evaluates $\mu$ and $\varepsilon$ explicitly for i.i.d. adherence.
- [Maximum concentration bounds under oral nonadherence](maximum-concentration-bounds-under-oral-nonadherence.md) bounds $\sup c(t)$ and $\theta$.

## Sources

- Elijah D. Counterman and Sean D. Lawley, "Designing Drug Regimens that Mitigate Nonadherence", *Bulletin of Mathematical Biology* 84(1) (2022), 20, <https://doi.org/10.1007/s11538-021-00976-3>; section and equation locators verified in the authors' manuscript arXiv:2108.08358 (2021), Section 2 (Eqs. (3)–(16)) and Section 3.1–3.2 (Eqs. (17)–(25)), <https://doi.org/10.48550/arXiv.2108.08358>.
