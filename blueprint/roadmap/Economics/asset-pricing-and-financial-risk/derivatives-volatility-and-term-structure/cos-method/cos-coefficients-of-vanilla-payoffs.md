# Cosine coefficients of vanilla payoffs

Let $a < 0 < b$ and, for $[c, d] \subset [a, b]$ and integers $k \ge 0$, let
$\chi_k(c, d) = \int_c^d e^{y}\cos\bigl(k\pi\frac{y-a}{b-a}\bigr)dy$ and $\psi_k(c, d) = \int_c^d \cos\bigl(k\pi\frac{y-a}{b-a}\bigr)dy$.
Then, with $\omega_k = k\pi/(b - a)$,

$$
\chi_k(c, d) = \frac{1}{1 + \omega_k^2}\Bigl[\cos\bigl(\omega_k(d - a)\bigr)e^{d} - \cos\bigl(\omega_k(c - a)\bigr)e^{c} + \omega_k\sin\bigl(\omega_k(d - a)\bigr)e^{d} - \omega_k\sin\bigl(\omega_k(c - a)\bigr)e^{c}\Bigr],
$$

$$
\psi_k(c, d) = \begin{cases}\bigl[\sin\bigl(\omega_k(d - a)\bigr) - \sin\bigl(\omega_k(c - a)\bigr)\bigr]/\omega_k, & k \ne 0,\\ d - c, & k = 0.\end{cases}
$$

Consequently, for the payoffs $v(y, T) = [\alpha K(e^{y} - 1)]^{+}$ with $y = \ln(S_T/K)$, strike $K > 0$ and $\alpha = 1$
(call) or $\alpha = -1$ (put), the cosine coefficients of the [COS pricing formula](cos-pricing-formula.md) are

$$
V_k^{\mathrm{call}} = \frac{2}{b - a}K\bigl(\chi_k(0, b) - \psi_k(0, b)\bigr),\qquad V_k^{\mathrm{put}} = \frac{2}{b - a}K\bigl(-\chi_k(a, 0) + \psi_k(a, 0)\bigr).
$$

## Depends on

- [COS pricing formula](cos-pricing-formula.md)

## Proof depends on

None. Result 3.1 of the source is calculus: differentiating $e^{y}[\cos\omega(y - a) + \omega\sin\omega(y - a)]/(1 + \omega^2)$ gives $e^{y}\cos\omega(y - a)$, and the payoff coefficients follow by splitting the integral at $0$.

## Sources

- F. Fang and C. W. Oosterlee, "A novel pricing method for European options based on Fourier-cosine series expansions", *SIAM Journal on Scientific Computing* 31(2):826–848, 2009, <https://doi.org/10.1137/080718061>, Result 3.1 with formulas (20)–(23), and (24)–(25) for calls and puts (Section 3.1); the condition $a < 0 < b$ is the one under which (24) and (25) integrate the call over $[0, b]$ and the put over $[a, 0]$.
