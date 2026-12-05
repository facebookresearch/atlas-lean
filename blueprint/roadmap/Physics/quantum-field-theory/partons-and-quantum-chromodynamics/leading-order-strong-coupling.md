# Leading-order effective strong coupling

The leading-order running coupling of QCD with $n_f$ quark flavors is $\alpha_s(Q^2) = 12\pi/((33 - 2n_f)\ln(Q^2/\Lambda^2))$. It solves the one-loop renormalization-group equation and, for $n_f \le 16$, decreases to $0$ as $Q \to \infty$: asymptotic freedom, discovered by Gross and Wilczek and by Politzer.

**Definition.** For an integer $n_f \ge 0$, a scale $\Lambda > 0$ and $Q > \Lambda$,

$$
\alpha_s(Q^2) = \frac{12\pi}{(33 - 2n_f)\,\ln(Q^2/\Lambda^2)} ,
$$

and put $b_0 = (33 - 2n_f)/(12\pi)$.

**Facts to be proved.**

1. On $Q^2 > \Lambda^2$, $\alpha_s$ is smooth and satisfies

    $$
    \frac{d\alpha_s}{d\ln Q^2} = -\,b_0\, \alpha_s^2 .
    $$

2. Use fixed momentum units and write $t=\ln Q^2$. If $n_f\le16$, every positive solution on an interval $I$ of $t$ with nonempty interior has the displayed form for a unique $\Lambda>0$, with $\ln\Lambda^2<t$ for every $t\in I$ (equivalently, $\Lambda<Q$ throughout).
3. If $n_f \le 16$, then $b_0 > 0$, $\alpha_s > 0$, $\alpha_s$ is strictly decreasing in $Q$ and $\alpha_s(Q^2) \to 0$ as $Q \to \infty$; if $n_f \ge 17$ the formula is negative for $Q > \Lambda$ and the decreasing-to-zero behavior is lost.

The equation in item 1 is a truncation: the coefficient $b_0$ is the one-loop term of the QCD beta function, a perturbative result about the renormalized coupling, and the page asserts nothing about a nonperturbative construction of QCD. As a historical application, Feynman, Field and Fox used $n_f=4$ and a process-dependent correction $\pm C$ in the logarithmic denominator (their Eq. (3.1), p. 3323). With $C=0$ they reported a range of 0.3 to 0.7 GeV/$c$ for $\Lambda$ from the scale-breaking data they considered (p. 3324). That fitted range is not a consequence of the one-loop equation. The Review of Particle Physics states the renormalization-group equation $d\alpha_s/d\ln\mu_R^2 = -(b_0\alpha_s^2 + b_1\alpha_s^3 + \cdots)$ with $b_0 = (33 - 2n_f)/(12\pi)$ (Eq. (9.3)) and, keeping only the $b_0$ term at fixed $n_f$, the solution $\alpha_s(\mu_R^2) = (b_0\ln(\mu_R^2/\Lambda^2))^{-1}$ with $\Lambda$ a constant of integration (Sec. 9.1.1).

## Worked comparison: one fixed-flavor theory

Take three massless quark flavors, no heavier ones, and one fixed $\Lambda>0$. Set the renormalization scale $\mu_R=Q>\Lambda$ in both evaluations. Then $33-2n_f=27$ and $b_0=9/(4\pi)$. The running variable is $L=\ln(Q^2/\Lambda^2)=2\ln(Q/\Lambda)$, so $d\alpha_s/dL=-b_0\alpha_s^2$. If one differentiates with respect to $\ln(Q/\Lambda)$ instead, the right-hand side acquires a factor of two.

$$
\alpha_s((10\Lambda)^2)=\frac{4\pi}{9\ln 100}\simeq 0.3032,\qquad
\alpha_s((100\Lambda)^2)=\frac{4\pi}{9\ln 10000}\simeq 0.1516.
$$

The second denominator is exactly twice the first: $10000=100^2$, hence $\ln 10000=2\ln 100$. The coupling therefore halves **in this one-loop model**. The reason is that the logarithm doubles, not that every tenfold increase of $Q$ halves the coupling. No flavor threshold is crossed: this is one theory with the same three flavors at both scales, not a run through the physical charm or bottom masses. In physical QCD a heavy-flavor threshold calls for matching between effective theories ([Particle Data Group, §9.1.1, Eqs. (9.3)–(9.4)](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-qcd.pdf)).

**Limiting case.** As $Q\downarrow\Lambda$ from above, $L\downarrow0$ and the expression diverges. Calculating $b_0$ and neglecting higher powers of $\alpha_s$ are perturbative steps; integrating the truncated equation and comparing its two values are exact algebra and calculus. Near the pole there is no small coupling to control the truncation. Confinement concerns physical states: isolated colored quarks and gluons are not observed, whereas hadrons are color singlets. The pole establishes neither that fact nor a Yang–Mills mass gap. See [Tong, *The Standard Model*, §3.1.1, Eqs. (3.11)–(3.15), and §3.1.5, “A Long Distance Confining Force”](https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf).

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1 is differentiation. For item 2, $d(1/\alpha_s)/dt=b_0$, so $t_* = t-1/(b_0\alpha_s)$ is constant on $I$. Positivity gives $t_*<t$ at each point. Taking $\Lambda=e^{t_*/2}$ in the fixed units gives the formula and proves uniqueness. An open interval can have $t_*$ as its left endpoint. Item 3 reads off signs; $33 - 2n_f > 0$ exactly when $n_f \le 16$. Deriving $b_0$ from QCD Feynman rules (the one-loop gluon, ghost and quark vacuum-polarization graphs in a gauge-invariant regularization) is a separate, much larger node not proposed here.

## Sources

- R. P. Feynman, R. D. Field and G. C. Fox, "Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets", Physical Review D 18 (1978), 3320–3343: Sec. III A, Eq. (3.1), p. 3323, and the range of $\Lambda$, p. 3324. https://doi.org/10.1103/PhysRevD.18.3320. Open copy of the published article (a scan of the journal pages) in the authors' institutional repository: https://authors.library.caltech.edu/records/a8xmb-q6107 (file: https://authors.library.caltech.edu/api/records/a8xmb-q6107/files/FEYprd78.pdf/content; pp. 3323–3324 are pages 4–5 of the file)
- J. Huston, K. Rabbertz and G. Zanderighi, "Quantum Chromodynamics" (revised August 2023), in S. Navas et al. (Particle Data Group), Review of Particle Physics, Physical Review D 110 (2024), 030001, Sec. 9.1.1, Eq. (9.3) and the one-loop solution that follows Eq. (9.4). https://pdg.lbl.gov/2024/reviews/rpp2024-rev-qcd.pdf
- D. J. Gross and F. Wilczek, "Ultraviolet Behavior of Non-Abelian Gauge Theories", Physical Review Letters 30 (1973), 1343–1346. https://doi.org/10.1103/PhysRevLett.30.1343
- H. D. Politzer, "Reliable Perturbative Results for Strong Interactions?", Physical Review Letters 30 (1973), 1346–1349. https://doi.org/10.1103/PhysRevLett.30.1346
