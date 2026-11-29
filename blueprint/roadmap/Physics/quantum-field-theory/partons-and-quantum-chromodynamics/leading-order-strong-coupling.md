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

2. If $n_f \le 16$, every positive solution of this differential equation on an interval of values of $\ln Q^2$ is of the form above for a unique $\Lambda$ below that interval.
3. If $n_f \le 16$, then $b_0 > 0$, $\alpha_s > 0$, $\alpha_s$ is strictly decreasing in $Q$ and $\alpha_s(Q^2) \to 0$ as $Q \to \infty$; if $n_f \ge 17$ the formula is negative for $Q > \Lambda$ and the decreasing-to-zero behavior is lost.

The equation in item 1 is a truncation: the coefficient $b_0$ is the one-loop term of the QCD beta function, a perturbative result about the renormalized coupling, and the page asserts nothing about a nonperturbative construction of QCD. Feynman, Field and Fox use the formula with $n_f = 4$ and an additional process-dependent constant in the denominator, $\ln(Q^2/\Lambda^2) \pm C$; they fit $\Lambda$ to data, which is outside the page.

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1 is differentiation. Item 2: $d(1/\alpha_s)/d\ln Q^2 = b_0$ integrates to $1/\alpha_s = b_0(\ln Q^2 - \ln\Lambda^2)$. Item 3 reads off signs; $33 - 2n_f > 0$ exactly when $n_f \le 16$. Deriving $b_0$ from QCD Feynman rules (the one-loop gluon, ghost and quark vacuum-polarization graphs in a gauge-invariant regularization) is a separate, much larger node not proposed here.

## Sources

- R. P. Feynman, R. D. Field and G. C. Fox, "Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets", Physical Review D 18 (1978), 3320–3343, Eq. (3.1), p. 3323. https://doi.org/10.1103/PhysRevD.18.3320. Open copy of the published article in the authors' institutional repository: https://authors.library.caltech.edu/records/a8xmb-q6107
- D. J. Gross and F. Wilczek, "Ultraviolet Behavior of Non-Abelian Gauge Theories", Physical Review Letters 30 (1973), 1343–1346. https://doi.org/10.1103/PhysRevLett.30.1343
- H. D. Politzer, "Reliable Perturbative Results for Strong Interactions?", Physical Review Letters 30 (1973), 1346–1349. https://doi.org/10.1103/PhysRevLett.30.1346
