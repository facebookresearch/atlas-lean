# Goldston–Montgomery equivalence between pair correlation and prime variance

Assuming the Riemann hypothesis, Montgomery's asymptotic $F(\alpha, T) \sim 1$ for $|\alpha| \ge 1$ is equivalent to the conjectural variance asymptotic for primes in short intervals $[x, x + \delta x]$.

Assume the Riemann hypothesis, and let $\psi(x) = \sum_{n \le x} \Lambda(n)$. Then the following two statements are equivalent:

1. **Strong pair-correlation asymptotic**: For every fixed $B \ge 1$, uniformly for $1 \le \alpha \le B$,

$$
F(\alpha, T) = 1 + o(1) \qquad (T \to \infty).
$$

2. **Short-interval prime variance asymptotic**: For every fixed $0 < B_1 \le B_2 < 1$, uniformly for $X^{-B_2} \le \delta \le X^{-B_1}$,

$$
\int_1^X \bigl(\psi(x + \delta x) - \psi(x) - \delta x\bigr)^2 dx = \left(\frac{1}{2} + o(1)\right) \delta X^2 \log\!\left(\frac{1}{\delta}\right)
\qquad (X \to \infty).
$$

In particular, the pair-correlation conjecture controls the second moment of primes in short intervals down to scales $\delta = X^{-1 + \varepsilon}$, just above the average gap $\log X / X$.

## Depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation form factor $F(\alpha, T)$](montgomery-form-factor.md)
- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/von-mangoldt-function.md)

## Proof depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation form factor $F(\alpha, T)$](montgomery-form-factor.md)
- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/von-mangoldt-function.md)
- [Montgomery's pair-correlation theorem for $|\alpha| < 1$](montgomery-pair-correlation-theorem.md)
- [Riemann–von Mangoldt explicit formula for the Chebyshev function](../explicit-formulas-and-zero-distribution/von-mangoldt-explicit-formula-psi.md)

## Expansion

Break the proof into: (1) expressing $\psi(x + \delta x) - \psi(x) - \delta x$ under RH via the truncated explicit formula as $-\sum_{|\gamma| \le T} \frac{x^{1/2 + i\gamma}}{1/2 + i\gamma}((1 + \delta)^{1/2 + i\gamma} - 1) + O(\dots)$; (2) applying Plancherel's theorem in the logarithmic variable $u = \log x$ to rewrite the weighted variance $\int_0^\infty (\psi(e^u + \delta e^u) - \psi(e^u) - \delta e^u)^2 e^{-2u} W(u)\,du$ as an integral against the Fejér-like kernel $\bigl|\frac{(1 + \delta)^{i\tau} - 1}{i\tau}\bigr|^2$ times the form factor $F(\alpha, T)$ at $T \approx \delta^{-1}$; (3) proving Tauberian transfer theorems in both directions between $F(\alpha, T) \sim 1$ (using $F(\alpha, T) \ge 0$) and the variance integral $J(X, \delta) \sim \tfrac{1}{2}\delta X^2 \log(1/\delta)$ (Goldston–Montgomery 1987, Lemmas 1–8 and Theorem 2).

## Sources

- D. A. Goldston and H. L. Montgomery, *Pair correlation of zeros and primes in short intervals*, in *Analytic Number Theory and Diophantine Problems*, Progress in Mathematics 70, Birkhäuser (1987), pp. 183–203, Theorem 2.
- D. A. Goldston, *Notes on pair correlation of zeros and prime numbers*, in *Recent Perspectives in Random Matrix Theory and Number Theory*, [LMS Lecture Note Series 322, Cambridge University Press (2005), 79–110](https://doi.org/10.1017/CBO9780511550492.005), Section 7.
