# Leading-order quadrupole chirp of a quasi-circular binary

If a circular binary loses orbital energy only through quadrupole radiation, its gravitational-wave frequency obeys $\dot f = \tfrac{96}{5}\pi^{8/3}(G\mathcal{M}/c^3)^{5/3} f^{11/3}$, which depends on the masses only through the chirp mass. The model's frequency blows up at a finite time $t_c$; that endpoint belongs to the equation, not to the merger.

Let $G, c > 0$, $m_1, m_2 > 0$, $M = m_1 + m_2$, $\mu = m_1 m_2 / M$ and let $\mathcal{M}$ be the [chirp mass](chirp-mass-of-a-binary.md). Fix an initial separation $a_0 > 0$. The *adiabatic quadrupole model* is the maximal $C^1$ solution $a \colon [0, t^*) \to (0, \infty)$ with $a(0) = a_0$ along which the orbit is instantaneously circular with Kepler frequency $\Omega = \sqrt{GM/a^3}$, orbital energy $E = -G\mu M/(2a)$, and

$$
\frac{dE}{dt} = -L(a), \qquad L(a) = \frac{32}{5} \frac{G^4 \mu^2 M^3}{c^5 a^5} ,
$$

the [quadrupole luminosity of a circular binary](quadrupole-luminosity-of-a-circular-binary.md). Define

$$
t_c = \frac{5}{256} \frac{c^5 a_0^4}{G^3 \mu M^2} .
$$

Along the model write $f = \Omega/\pi$ for the gravitational-wave frequency and $\tau = t_c - t$.

1. The maximal solution exists, is unique and is defined exactly on $[0, t_c)$, that is $t^* = t_c$. On that interval $\dot a = -\dfrac{64}{5} \dfrac{G^3 \mu M^2}{c^5 a^3}$ and $a(t)^4 = a_0^4 - \dfrac{256}{5}\dfrac{G^3 \mu M^2}{c^5}\, t$, and $a(t) \to 0$ as $t \to t_c^-$.
2. On $[0, t_c)$, $\dot f = \dfrac{96}{5}\, \pi^{8/3} \Big(\dfrac{G\mathcal{M}}{c^3}\Big)^{5/3} f^{11/3}$, equivalently $\mathcal{M} = \dfrac{c^3}{G}\Big(\dfrac{5}{96}\, \pi^{-8/3} f^{-11/3} \dot f\Big)^{3/5}$.
3. For $0 < \tau \le t_c$, $f(\tau) = \dfrac{1}{8\pi} \Big(\dfrac{5}{\tau}\Big)^{3/8} \Big(\dfrac{G\mathcal{M}}{c^3}\Big)^{-5/8}$, equivalently $\tau = \dfrac{5}{256} \Big(\dfrac{G\mathcal{M}}{c^3}\Big)^{-5/3} (\pi f)^{-8/3}$.
4. The number of gravitational-wave cycles while $f$ rises from $f_1$ to $f_2$, with $f(0) \le f_1 < f_2$, is

    $$
    N = \frac{1}{32\, \pi^{8/3}} \Big(\frac{G\mathcal{M}}{c^3}\Big)^{-5/3} \big(f_1^{-5/3} - f_2^{-5/3}\big) .
    $$

**Validity and end of regime.** Parts 1 to 4 are exact consequences of the model, not of general relativity, and $t_c$ is the mathematical endpoint of its maximal solution, where $a \to 0$ and $f \to \infty$. The model approximates a real binary while (i) the orbital speed is small, $v/c = (\pi G M f / c^3)^{1/3} \ll 1$, post-Newtonian corrections to the phase entering at relative order $(v/c)^2$; (ii) the evolution is adiabatic, $\dot f / f^2 = \tfrac{96}{5}\pi^{8/3}(G\mathcal{M}f/c^3)^{5/3} \ll 1$; (iii) the orbit is circular, eccentricity having decayed; and (iv) the bodies are point-like and nonspinning to the order considered. The endpoint $t_c$ is not the time of merger: the bodies come into contact, and the model has already ceased to apply, at a finite separation before $t_c$. For comparable masses the description is conventionally ended near the gravitational-wave frequency of the innermost stable circular orbit of a test particle around a Schwarzschild black hole of mass $M$,

$$
f_{\mathrm{ISCO}} = \frac{c^3}{6^{3/2}\, \pi\, G M} \approx 4.4\ \mathrm{kHz} \times \frac{M_\odot}{M} ,
$$

which marks the onset of the strong-field regime treated as the [numerical-relativity coalescence problem](numerical-relativity-coalescence-problem.md), not a sharp boundary.

## Depends on

- [Chirp mass of a binary](chirp-mass-of-a-binary.md): the mass parameter of parts 2 to 4
- [Quadrupole luminosity of a circular binary](quadrupole-luminosity-of-a-circular-binary.md): the energy loss that drives the evolution

## Proof depends on

- [Quadrupole luminosity of a circular binary](quadrupole-luminosity-of-a-circular-binary.md): the luminosity formula in both of its forms
- [Chirp mass of a binary](chirp-mass-of-a-binary.md): rewriting $\mu M^{2/3}$ powers in terms of $\mathcal{M}$

## Expansion

Part 1: $\dot E = (G\mu M / 2a^2)\, \dot a = -L(a)$ gives $\dot a$; the right-hand side is locally Lipschitz on $(0, \infty)$, so the solution is unique, and $\frac{d}{dt} a^4 = 4a^3 \dot a$ is constant, which gives the explicit solution, its interval $[0, t_c)$ and the limit $a \to 0$. Part 2: $f^2 = GM/(\pi^2 a^3)$ gives $\dot f / f = -\tfrac32 \dot a / a$, and eliminating $a$ with part 1 leaves $\mu M^{2/3} = \mathcal{M}^{5/3}$. Part 3 integrates the separable equation of part 2 on the maximal solution, where $f \to \infty$ as $\tau \to 0$. Part 4: $dN = f\, dt = f\, df / \dot f$ and $\int f^{-8/3} df = \tfrac35 (f_1^{-5/3} - f_2^{-5/3})$. A good expansion also adds the 1PN correction to $\dot f$ as a separate page and states the error of the leading-order phase over a frequency band.

## Sources

- P. C. Peters, "Gravitational Radiation and the Motion of Two Point Masses", *Physical Review* 136 (1964), B1224–B1232. [doi:10.1103/PhysRev.136.B1224](https://doi.org/10.1103/PhysRev.136.B1224)
- C. Cutler and É. É. Flanagan, "Gravitational waves from merging compact binaries: How accurately can one extract the binary's parameters from the inspiral waveform?", *Physical Review D* 49 (1994), 2658–2697. [doi:10.1103/PhysRevD.49.2658](https://doi.org/10.1103/PhysRevD.49.2658); [arXiv:gr-qc/9402014v1](https://arxiv.org/abs/gr-qc/9402014v1), §II.C, Eqs. (12)–(17) (the Newtonian quadrupole model in units $G = c = 1$: Kepler frequency, $\dot r = -\tfrac{64}{5}\mu M^2/r^3$, $r^4 \propto t_c - t$, $f = \Omega/\pi$, $\dot f = \tfrac{96}{5}\pi^{8/3}\mathcal M^{5/3} f^{11/3}$ and the phase), pp. 15–16, and p. 17 (the inspiral is cut off at $r \approx 6M$, i.e. $f = (6^{3/2}\pi M)^{-1}$).
- L. Blanchet, "Gravitational Radiation from Post-Newtonian Sources and Inspiralling Compact Binaries", *Living Reviews in Relativity* 17 (2014), 2. [doi:10.12942/lrr-2014-2](https://doi.org/10.12942/lrr-2014-2); [arXiv:1310.1528v2](https://arxiv.org/abs/1310.1528v2), §1.2, Eqs. (4) and (9)–(11), pp. 9–10 (the quadrupole energy flux and balance; at $e = 0$, Eq. (11) is the period form of the chirp law).
- B. P. Abbott et al. (LIGO Scientific Collaboration and Virgo Collaboration), "Observation of Gravitational Waves from a Binary Black Hole Merger", *Physical Review Letters* 116 (2016), 061102. [doi:10.1103/PhysRevLett.116.061102](https://doi.org/10.1103/PhysRevLett.116.061102)
