# Low-temperature electronic heat capacity of a Sommerfeld metal

Applying the Sommerfeld expansion at fixed electron density $n > 0$ gives a quadratic chemical-potential shift and a linear low-temperature electronic specific heat $c_V(T) = \frac{\pi^2}{3}k_B^2 T\,g(E_F) + O(T^3)$, reducing to $\frac{\pi^2}{2} n k_B (T/T_F)$ for free electrons.

**Theorem.** Consider a three-dimensional free-electron gas of fixed density $n > 0$ with density of states $g(E) = \frac{1}{2\pi^2}(2m/\hbar^2)^{3/2}\sqrt{E}\,\mathbf{1}_{E > 0}$, Fermi energy $E_F > 0$, and Fermi temperature $T_F = E_F/k_B$. Let $\mu(T)$ be uniquely determined by particle-number conservation $n = \int_0^\infty g(E)f_{\mathrm{FD}}(E; \mu(T), T)\,dE$, and let $u(T) = \int_0^\infty E\,g(E)f_{\mathrm{FD}}(E; \mu(T), T)\,dE$ be the internal energy per unit volume. Then as $T/T_F \to 0^+$:

**1. Chemical potential shift.**

$$
\mu(T) = E_F - \frac{\pi^2}{6}(k_B T)^2 \frac{g'(E_F)}{g(E_F)} + O\!\left(E_F\left(\frac{T}{T_F}\right)^4\right) = E_F\left[1 - \frac{\pi^2}{12}\left(\frac{T}{T_F}\right)^2 + O\!\left(\left(\frac{T}{T_F}\right)^4\right)\right].
$$

**2. Internal energy and linear specific heat.**

$$
u(T) = u_0 + \frac{\pi^2}{6}(k_B T)^2 g(E_F) + O\!\left(n E_F\left(\frac{T}{T_F}\right)^4\right),
$$

and the constant-volume electronic heat capacity per unit volume $c_V(T) = (\partial u / \partial T)_n$ obeys

$$
c_V(T) = \frac{\pi^2}{3}k_B^2 T\,g(E_F) + O\!\left(n k_B\left(\frac{T}{T_F}\right)^3\right) = \frac{\pi^2}{2} n k_B \frac{T}{T_F} + O\!\left(n k_B\left(\frac{T}{T_F}\right)^3\right).
$$

More generally, for any band density of states $g$ that is $C^3$ and strictly positive at $E_F$, the leading term $c_V(T) = \frac{\pi^2}{3}k_B^2 T\,g(E_F)$ depends only on $g(E_F)$.

## Context

Resolves the classical equipartition paradox ($\frac{3}{2}n k_B$) for metals: Pauli exclusion restricts thermal excitation to a fraction $O(T/T_F)$ of electrons within $k_B T$ of the Fermi surface.

## Depends on

- [Sommerfeld free-electron Fermi sphere and density of states](../semiclassical-electron-transport/sommerfeld-free-electron-fermi-sphere.md)
- [Sommerfeld asymptotic expansion of Fermi–Dirac integrals](sommerfeld-expansion-for-fermi-integrals.md)

## Proof depends on

- [Sommerfeld free-electron Fermi sphere and density of states](../semiclassical-electron-transport/sommerfeld-free-electron-fermi-sphere.md)
- [Sommerfeld asymptotic expansion of Fermi–Dirac integrals](sommerfeld-expansion-for-fermi-integrals.md)

## Expansion

Apply the Sommerfeld expansion to $H = g$ and $H(E) = E g(E)$. Particle conservation fixes $(\mu - E_F)g(E_F) = -\frac{\pi^2}{6}(k_B T)^2 g'(E_F) + O(T^4)$. Substituting this shift into

$$
u(T) - u_0 = E_F(\mu - E_F)g(E_F) + \frac{\pi^2}{6}(k_B T)^2\big(g(E_F) + E_F g'(E_F)\big) + O(T^4)
$$

cancels the $E_F g'(E_F)$ terms identically, leaving $\frac{\pi^2}{6}(k_B T)^2 g(E_F)$. Differentiating with respect to $T$ and substituting $g(E_F) = 3n/(2E_F)$ completes the proof.

## Sources

- A. Sommerfeld, "Zur Elektronentheorie der Metalle auf Grund der Fermischen Statistik", *Zeitschrift für Physik* 47, 1–32 (1928), [doi.org](https://doi.org/10.1007/BF01391052).
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 2, Eqs. (2.77)–(2.83), pp. 46–48.
- C. Kittel, *Introduction to Solid State Physics*, 8th ed. (Wiley, 2005), Chapter 6, Eqs. (35)–(39), pp. 142–145.
