# Blanchet-Carrillo-Masmoudi theorem on infinite-time aggregation at the critical mass 8 pi

At the critical mass $8\pi$, solutions of the planar Patlak–Keller–Segel system with finite second moment exist globally and concentrate in infinite time into a Dirac mass at the conserved centre of mass.

Let $u_0 \ge 0$ on $\mathbb{R}^2$ satisfy $\int u_0 = 8\pi$, $\int \lvert x\rvert^2 u_0 < \infty$ and $\int u_0\lvert\log u_0\rvert < \infty$, and consider $u_t = \Delta u - \nabla\cdot(u\nabla c)$, $c = -\tfrac{1}{2\pi}\log\lvert\cdot\rvert * u$ on $\mathbb{R}^2 \times (0, \infty)$. Let $x_0 = \tfrac{1}{8\pi}\int x\,u_0(x)\,dx$.

**Theorem (Blanchet–Carrillo–Masmoudi 2008).** Under the hypotheses above there is a global free-energy solution $u$, its second moment is constant in time, and $u(t)$ converges narrowly to a Dirac mass:

$$
u(t, \cdot)\,dx \rightharpoonup 8\pi\,\delta_{x_0} \qquad (t \to \infty) .
$$

Below $8\pi$ solutions spread and above $8\pi$ they blow up in finite time; at exactly $8\pi$ the virial identity gives conservation of the second moment, the free energy stays bounded below by the logarithmic Hardy–Littlewood–Sobolev inequality, and concentration compactness forces aggregation only as $t \to \infty$.

## Depends on

None.

## Proof depends on

- [Mass conservation and free-energy dissipation in Keller–Segel](../../../../Biology/pattern-formation/chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/keller-segel-mass-conservation-and-free-energy.md)
- [Two-dimensional Keller–Segel virial identity](../../../../Biology/pattern-formation/chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/keller-segel-two-dimensional-virial-identity.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Free-energy solutions at critical mass and the logarithmic HLS lower bound
2. Virial identity: conservation of the second moment and of the centre of mass at mass 8 pi
3. Concentration compactness and identification of the limit as a Dirac mass

## Sources

- [A. Blanchet, J. A. Carrillo and N. Masmoudi, *Infinite time aggregation for the critical Patlak-Keller-Segel model in ℝ²*, Comm. Pure Appl. Math. 61 (2008), 1449-1481](https://doi.org/10.1002/cpa.20225)
