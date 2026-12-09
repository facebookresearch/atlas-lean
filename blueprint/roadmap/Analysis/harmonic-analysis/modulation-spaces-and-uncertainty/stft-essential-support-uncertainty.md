# Essential-support concentration uncertainty for the STFT

No unit-norm signal and window can concentrate a large fraction of their Short-Time Fourier Transform energy on a phase-space set of arbitrarily small measure: combining Hölder's inequality with Lieb's sharp $L^p$ STFT bound enforces an explicit lower bound on the Lebesgue measure of any essential support.

Let $d \ge 1$, let $f, g \in L^2(\mathbb{R}^d)$ satisfy $\|f\|_{L^2(\mathbb{R}^d)} = \|g\|_{L^2(\mathbb{R}^d)} = 1$, and let $U \subseteq \mathbb{R}^{2d}$ be a measurable set with Lebesgue measure $|U|$ such that

$$
\iint_U |V_g f(x, \omega)|^2\,dx\,d\omega \ge 1 - \varepsilon
$$

for some $0 \le \varepsilon < 1$. Then:

1. Directly from $|V_g f(x, \omega)| \le \|f\|_2 \|g\|_2 = 1$, one has $|U| \ge 1 - \varepsilon$.
2. Applying Hölder's inequality with conjugate exponents $p/2$ and $p/(p-2)$ together with Lieb's $L^p$ bound yields, for every $p > 2$,

$$
|U| \ge \left(\frac{p}{2}\right)^{2d / (p - 2)} (1 - \varepsilon)^{p / (p - 2)}.
$$

In particular, setting $p = 4$ gives $|U| \ge 2^d (1 - \varepsilon)^2$, and when $\varepsilon = 0$ (exact support in $U$), letting $p \to 2^+$ shows $|U| \ge e^d$.

## Depends on

- [Lieb's uncertainty principle for the Short-Time Fourier Transform](lieb-uncertainty-principle-for-stft.md)
- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)

## Proof depends on

- [Lieb's uncertainty principle for the Short-Time Fourier Transform](lieb-uncertainty-principle-for-stft.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](../time-frequency-representations/moyal-orthogonality-relation.md)

## Sources

- E. H. Lieb, *Integral bounds for radar ambiguity functions and Wigner distributions*, J. Math. Phys. 31 (1990), 594–599, [doi:10.1063/1.528894](https://doi.org/10.1063/1.528894).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 3, §3.3, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
