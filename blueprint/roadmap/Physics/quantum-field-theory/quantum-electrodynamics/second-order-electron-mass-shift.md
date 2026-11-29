# Second-order electron mass shift with Feynman's relativistic convergence factor

With each virtual photon propagator $k^{-2}$ multiplied by $C(k^2) = -\lambda^2/(k^2 - \lambda^2)$, the second-order electron self-energy is finite, and on the mass shell it shifts the mass by $m(e^2/2\pi)(3\ln(\lambda/m) + \tfrac34)$ up to terms that vanish as $\lambda/m \to \infty$.

**Convergence factor.** For $\lambda > 0$, Feynman's regulated photon propagator is

$$
\frac{C(k^2)}{k^2} = -\frac{\lambda^2}{k^2\,(k^2 - \lambda^2)} = \frac{1}{k^2} - \frac{1}{k^2 - \lambda^2},
$$

a difference of a massless and a mass-$\lambda$ propagator, with the poles fixed by $k^2 \to k^2 + i\delta$, $\delta \to 0^+$ (equivalently, $\lambda^2$ has an infinitesimal negative imaginary part). It is $O(|k|^{-4})$ at large $k$, against $O(|k|^{-2})$ without the factor.

**Theorem (to be stated in full).** Let $m > 0$, $\lambda > 0$, and let

$$
\Sigma_\lambda(p) = \frac{e^2}{\pi i} \int \gamma_\mu\, (\not p - \not k - m)^{-1}\, \gamma^\mu\, \frac{C(k^2)}{k^2}\, d^4k ,
$$

with Feynman's measure $d^4k = (2\pi)^{-2}\, dk_1\,dk_2\,dk_3\,dk_4$ and the pole prescriptions of the pole-prescription page for both the electron and the photon factors. Then the integral converges, and for every spinor $u$ with $\not p u = m u$, $p^2 = m^2$,

$$
\Sigma_\lambda(p)\, u = \Delta m(\lambda)\, u, \qquad \Delta m(\lambda) = m\,\frac{e^2}{2\pi}\left( 3 \ln\frac{\lambda}{m} + \frac34 \right) + m\,e^2\, r(\lambda/m),
$$

where $r(x) \to 0$ as $x \to \infty$.

Units: $\hbar = c = 1$ and Feynman's $e^2 = e^2/\hbar c \approx 1/137$. This is a fixed-order statement about one regulated Feynman integral, not a claim that interacting QED with a finite cutoff exists. Here the factor sits on the photon line only; Feynman notes (Sec. 7) that putting such factors on the electron lines of a closed loop loses gauge invariance.

## Depends on

- [Feynman's pole prescription sends positive energies forward and negative energies backward in time](feynman-pole-prescription.md)

## Proof depends on

- [Feynman's pole prescription sends positive energies forward and negative energies backward in time](feynman-pole-prescription.md)

## Expansion

This node is to be broken down. A good expansion adds pages for: (i) Feynman parametrization $1/(AB) = \int_0^1 dx\,[xA + (1-x)B]^{-2}$ for complex $A, B$ off a cut; (ii) the Minkowski momentum integrals $\int d^4k\,(k^2 - L + i\delta)^{-n}$ for $n = 2, 3$ (Feynman's Appendix A gives the formulas he uses), stated as limits $\delta \to 0^+$ of absolutely convergent integrals or after Wick rotation; (iii) the Dirac-matrix contractions $\gamma_\mu \gamma^\mu = 4$ and $\gamma_\mu \not a\, \gamma^\mu = -2\not a$, which follow from the Clifford relation Physlib already has; and (iv) the large-$\lambda$ asymptotics of the resulting parametric integral, with an explicit bound on $r$. Feynman's intermediate result for the matrix, his Eq. (20), is $(e^2/2\pi)[4m(\ln(\lambda/m) + \tfrac12) - \not p(\ln(\lambda/m) + \tfrac54)]$ up to terms of order $m/\lambda$; on $\not p u = mu$ it gives Eq. (21). Acceptance: the proof must recover both Eq. (21) constants for this $C$, and name the hypotheses under which the $\delta \to 0^+$ limits and the $k$ integration commute.

## Sources

- R. P. Feynman, "Space-Time Approach to Quantum Electrodynamics", Physical Review 76 (1949), 769–789: convergence factor Eqs. (16)–(17) and the choice $C(k^2) = -\lambda^2/(k^2 - \lambda^2)$, p. 776; self-energy Eqs. (19)–(20), p. 776; mass shift Eq. (21), p. 777; Appendix A. https://doi.org/10.1103/PhysRev.76.769
- R. P. Feynman, "Relativistic Cut-Off for Quantum Electrodynamics", Physical Review 74 (1948), 1430–1438 (the cutoff the 1949 paper uses). https://doi.org/10.1103/PhysRev.74.1430
