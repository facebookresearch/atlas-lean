# Quantum Coulomb scattering gives the Rutherford cross section

For nonrelativistic Schrödinger scattering by a pure Coulomb potential, the exact differential cross section equals the classical Rutherford formula $\big(\kappa/(4E)\big)^2 \csc^4(\theta/2)$ at every energy, although the scattering amplitude carries a logarithmic Coulomb phase.

Let $m > 0$, $\hbar > 0$, $\kappa \in \mathbb{R} \setminus \{0\}$ and $E = \hbar^2 k^2 / (2m)$ with $k > 0$, and set $\eta = m\kappa / (\hbar^2 k)$. The time-independent equation $-\tfrac{\hbar^2}{2m}\Delta\psi + \tfrac{\kappa}{r}\psi = E\psi$ on $\mathbb{R}^3 \setminus \{0\}$ has a solution, regular at the origin, of the form $\psi = e^{ikz} e^{-\pi\eta/2}\, \Gamma(1 + i\eta)\, {}_1F_1\big(-i\eta; 1; ik(r - z)\big)$, which as $r \to \infty$ with $0 < \theta < \pi$ splits into a distorted incident wave and an outgoing wave

$$\psi \sim e^{i(kz + \eta \log k(r - z))} + f(\theta)\, \frac{e^{i(kr - \eta \log 2kr)}}{r},$$

where, up to a sign convention in the logarithmic phases, $f(\theta) = -\dfrac{\eta}{2k \sin^2(\theta/2)}\, e^{-i\eta \log \sin^2(\theta/2) + 2i\sigma_0}$ with $\sigma_0 = \arg \Gamma(1 + i\eta)$; in every convention $|f(\theta)| = |\eta| / (2k\sin^2(\theta/2))$. Then for $0 < \theta < \pi$

$$|f(\theta)|^2 = \left(\frac{\kappa}{4E}\right)^2 \csc^4 \frac{\theta}{2},$$

which is the classical [Rutherford cross section](rutherford-scattering-cross-section.md) with $b = |\kappa|/E$. The first Born approximation, taken as the limit of a screened potential $\kappa e^{-r/a}/r$ as $a \to \infty$, gives the same $|f|^2$.

## Depends on

- [Rutherford scattering cross section](rutherford-scattering-cross-section.md): the classical formula the quantum result is compared with

## Proof depends on

None.

## Expansion

This node needs prerequisites that no page states yet. A good expansion contains: (1) the confluent hypergeometric function ${}_1F_1(a; c; z)$, its series and its asymptotic expansion for large $|z|$ along the imaginary axis (Kummer's transformation and the two-term asymptotics); (2) separation of the Coulomb equation in parabolic coordinates, giving the regular solution above; (3) a definition of the scattering amplitude for the long-range Coulomb potential, with the logarithmic phases in the incident and outgoing waves, and of the cross section as $|f|^2$; (4) the computation of $|f|^2$ using $|\Gamma(1 + i\eta)|^2 = \pi\eta / \sinh(\pi\eta)$; (5) separately, the Born amplitude of the screened potential and its limit. Each item is a page with its own statement; this page then follows from (3) and (4).

## Sources

- W. Gordon, "Über den Stoß zweier Punktladungen nach der Wellenmechanik", *Zeitschrift für Physik* 48 (1928), 180–191. [doi:10.1007/BF01351302](https://doi.org/10.1007/BF01351302)
- E. Rutherford, "The scattering of α and β particles by matter and the structure of the atom", *Philosophical Magazine*, Series 6, 21 (1911), 669–688, Section 3 (the classical formula). [doi:10.1080/14786440508637080](https://doi.org/10.1080/14786440508637080)
