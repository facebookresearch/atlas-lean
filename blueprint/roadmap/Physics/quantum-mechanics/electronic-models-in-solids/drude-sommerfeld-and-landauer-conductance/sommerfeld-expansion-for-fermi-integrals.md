# Sommerfeld asymptotic expansion of Fermi–Dirac integrals

For a smooth function $H$ of polynomial growth at infinity, integrating $H$ against the Fermi–Dirac distribution at small thermal energy $k_B T$ admits a low-temperature asymptotic series in even powers of $k_B T$ with leading correction $\frac{\pi^2}{6}(k_B T)^2 H'(\mu)$.

**Theorem.** Let $f_{\mathrm{FD}}(E; \mu, T) = \big(e^{(E - \mu)/(k_B T)} + 1\big)^{-1}$ be the Fermi–Dirac occupation function for $\mu \in \mathbb{R}$, $k_B > 0$, and $T > 0$. Let $[\mu_1, \mu_2] \subset (E_0, \infty)$ be a compact interval of chemical potentials. Suppose $H : \mathbb{R} \to \mathbb{R}$ vanishes for $E < E_0$, is $C^4$ on an open neighborhood of $[\mu_1, \mu_2]$, is locally integrable on $\mathbb{R}$, and satisfies $|H(E)| \le C(1 + |E|^p)$ for constants $C > 0$ and $p \ge 0$. Then as $T \to 0^+$, uniformly for $\mu \in [\mu_1, \mu_2]$,

$$
\int_{-\infty}^{\infty} H(E)\,f_{\mathrm{FD}}(E; \mu, T)\,dE = \int_{-\infty}^{\mu} H(E)\,dE + \frac{\pi^2}{6}(k_B T)^2 H'(\mu) + O\big((k_B T)^4\big).
$$

More generally, if $H$ is $C^{2N}$ on a neighborhood of $[\mu_1, \mu_2]$, the expansion holds uniformly for $\mu \in [\mu_1, \mu_2]$ in even powers of $k_B T$:

$$
\int_{-\infty}^{\infty} H(E)\,f_{\mathrm{FD}}(E; \mu, T)\,dE = \int_{-\infty}^{\mu} H(E)\,dE + \sum_{n=1}^{N-1} a_n (k_B T)^{2n} H^{(2n-1)}(\mu) + O\big((k_B T)^{2N}\big),
$$

with $a_n = 2(1 - 2^{1-2n})\zeta(2n)$ (so $a_1 = \pi^2/6$ and $a_2 = 7\pi^4/360$).

## Context

Standard analytical tool for low-temperature degenerate Fermi gases ($k_B T \ll \mu$). The cutoff $H(E) = 0$ for $E < E_0$ guarantees convergence at $-\infty$ where $f_{\mathrm{FD}} \to 1$, and matches physical band bottoms such as $E_0 = 0$ for free electrons.

## Depends on

- [Fermi–Dirac occupation of independent modes](../../../quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md)

## Proof depends on

- [Fermi–Dirac occupation of independent modes](../../../quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md)

## Expansion

Define $K(E) = \int_{E_0}^E H(E')\,dE'$ and integrate by parts to obtain $\int K(E)(-\partial_E f_{\mathrm{FD}})\,dE$. Substitute $x = (E - \mu)/(k_B T)$, split into $|x| \le \delta/(k_B T)$ and exponentially small tails, Taylor-expand $K(\mu + k_B T x)$ around $x = 0$, and use evenness of $\frac{e^x}{(e^x+1)^2}$ with the moments

$$
\int_{-\infty}^{\infty} \frac{x^{2n} e^x}{(e^x + 1)^2}\,dx = 2(2n)!(1 - 2^{1-2n})\zeta(2n).
$$

## Sources

- A. Sommerfeld, "Zur Elektronentheorie der Metalle auf Grund der Fermischen Statistik", *Zeitschrift für Physik* 47, 1–32 (1928), [doi.org](https://doi.org/10.1007/BF01391052).
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Appendix C, Eqs. (C.1)–(C.14), pp. 760–761.
