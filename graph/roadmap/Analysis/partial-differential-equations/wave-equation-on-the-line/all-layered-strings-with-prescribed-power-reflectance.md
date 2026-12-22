# All layered strings with prescribed power reflectance

Consider $N\ge1$ interfaces between $N+1$ lossless string media, with semi-infinite exterior media, incidence from the left and no incidence from the far right. In each medium density $m$ and tension $k$ are constant and positive, displacement and traction $ku_x$ are continuous across an interface, and $c=\sqrt{k/m}$, $Z=k/c$ denote wave speed and impedance. Every finite layer has the same known one-way travel time $\tau>0$. Label the interface coefficients $r_j=(Z_j-Z_{j+1})/(Z_j+Z_{j+1})\in(-1,1)$, $0\le j<N$. **Matched** interfaces ($r_j=0$) are allowed. Measure at the first interface in the round-trip delay variable $z=e^{i\phi}$, where $\phi$ is frequency times $2\tau$ up to the choice of Fourier sign. The data are the reflected power fraction $R(\phi)=|H(e^{i\phi})|^2$, not the complex displacement amplitude $H$.

A prescribed real $2\pi$-periodic curve $R$ is realizable exactly when it is even, $0\le R(\phi)<1$ at every angle, and $F=1/(1-R)$ is a trigonometric polynomial of degree at most $N-1$. For an even real trigonometric polynomial, degree is the largest nonzero Laurent index in $z=e^{i\phi}$, with constants assigned degree zero. The following recovers and counts **all ordered coefficient lists of length $N$**.

Let $D$ be the unique real polynomial zero-free on the closed unit disk, with $D(0)>0$ and $|D|^2=F$ on the unit circle. A list determines its amplitude through $H_N=0$, $H_j=(r_j+zH_{j+1})/(1+r_jzH_{j+1})$ for $j=N-1,\ldots,0$, and $H=H_0$. For every real polynomial $P$ of degree at most $N-1$ with $|P|^2=F-1$, strip $H=P/D$ by inverting this recursion, with $r_j=H_j(0)$. This gives a bijection between those numerators and all the lists; each list specifies all impedance ratios. There is one undetermined positive impedance scale unless an exterior impedance is fixed. The physical lengths and wave speeds are not individually determined by the travel time and the impedances.

If $R\not\equiv0$, put $d=\deg F$, $G=F-1$ and $S(z)=z^dG(z)$, using the Laurent polynomial for $G$. For nonconstant $G$, $S$ is a real polynomial of degree $2d$ with nonzero constant term. Partition its off-unit-circle roots into orbits under conjugation and reciprocation. An orbit is a real reciprocal pair or a nonreal quadruple; let $m_O$ be the multiplicity of **one** root in the orbit. The number of distinct ordered impedance-ratio lists is

$$2(N-d)\prod_{O}(m_O+1).$$

Unit-circle roots require half their multiplicity in the numerator and contribute no choice. The minimum number of interfaces for this nonzero curve is $d+1$. A leading delay of $j$ round trips (that is, $P=z^jQ$ with $Q(0)\neq0$, so that $H$ vanishes to order exactly $j$ at $z=0$ and the first $j$ interfaces are matched) increases the minimum for that particular amplitude to $d+j+1$, where $0\le j\le N-1-d$. For nonzero constant $R$ the product is empty and there are exactly $2N$ lists: one nonmatched interface, with either reflection sign, in any of the $N$ positions. For $R\equiv0$ there is just the all-matched list, with no nonmatched interface required.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](classical-solution-of-the-wave-equation-on-the-line.md)

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](d-alembert-s-formula.md)
- [Blaschke factors](../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md)
- [Rouché's theorem on a disc](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Expansion

A good expansion links pages for:

- Real spectral factors of the measured power and the possible reciprocal root choices.
- Recovery of interface reflections by removing one layer at a time, including the possible initial delays.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=81), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6, Example 2.6.5, printed p. 71, for matching two traveling profiles across one interface with continuous displacement and scaled derivative. The main result is derived here.
