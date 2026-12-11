# Upward exit observed at Poisson arrival times

Let $X$ be a [spectrally negative Lévy process](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/spectrally-negative-levy-process.md) with Laplace exponent $\psi$, right inverse $\Phi$ and [scale function](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md) $W = W^{(0)}$, and for $x \ge 0$ and $\theta \ge 0$ let

$$Z(x, \theta) = e^{\theta x}\Bigl(1 - \psi(\theta) \int_0^x e^{-\theta y} W(y)\, dy\Bigr).$$

Let $\lambda > 0$, let $(T_i)_{i \ge 1}$ be the arrival times of a Poisson process of rate $\lambda$ independent of $X$, and for $a \ge 0$ let $T_a^+ = \min\{T_i : X(T_i) > a\}$ and $\tau_0^- = \inf\{t \ge 0 : X(t) < 0\}$, with $\min \emptyset = \inf \emptyset = \infty$. Then for $a, \theta \ge 0$ and $0 \le x \le a$,

$$E_x\bigl[e^{-\theta(X(T_a^+) - a)};\, T_a^+ < \infty\bigr] = \frac{\Phi(\lambda) - \Phi(0)}{\Phi(\lambda) + \theta}\, e^{-\Phi(0)(a - x)},$$

$$E_x\bigl[e^{-\theta(X(T_a^+) - a)};\, T_a^+ < \tau_0^-\bigr] = \frac{\lambda}{\Phi(\lambda) + \theta}\, \frac{W(x)}{Z(a, \Phi(\lambda))}.$$

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/spectrally-negative-levy-process.md): $X$, $\psi$ and $\Phi$; $P_x$ as on the [Lévy process](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/levy-process.md) page.
- [Scale functions of a spectrally negative Lévy process](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md): $W$.

## Proof depends on

No proof is written here yet.

## Sources

- H. Albrecher, J. Ivanovs and X. Zhou, "Exit identities for Lévy processes observed at Poisson arrival times", *Bernoulli* 22(3):1364–1382, 2016, <https://doi.org/10.3150/15-BEJ695>, Section 1 (the times $T_a^+$ and $\tau_0^-$), Section 2, equation (3) (the function $Z(x, \theta)$), and Theorem 3.1, equations (16) and (17), with killing rate $q = 0$.
