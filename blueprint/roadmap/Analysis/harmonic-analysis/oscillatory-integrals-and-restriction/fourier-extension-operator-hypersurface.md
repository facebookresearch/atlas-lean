# Fourier extension operator for a smooth hypersurface

The Fourier extension operator $E_S$ maps functions on a compact smooth hypersurface $S \subset \mathbb{R}^d$ with smooth surface measure $\sigma$ to functions on $\mathbb{R}^d$ as the formal adjoint of Fourier restriction to $S$.

Let $d \ge 2$, let $S \subset \mathbb{R}^d$ be a compact smooth $(d-1)$-dimensional hypersurface (possibly with boundary), and let $d\sigma = \beta\,d\mathcal{H}^{d-1}|_S$ be a finite smooth surface measure on $S$ with density $\beta \in C_c^\infty(S; [0, \infty))$.

For every $g \in L^1(S, \sigma)$, the Fourier extension operator (adjoint Fourier restriction operator) $E_S g : \mathbb{R}^d \to \mathbb{C}$ is defined pointwise by

$$E_S g(x) = \int_S g(\xi) e^{2\pi i x \cdot \xi}\,d\sigma(\xi), \qquad x \in \mathbb{R}^d.$$

By Fubini's theorem, for every Schwartz function $f \in \mathcal{S}(\mathbb{R}^d)$ and every $g \in L^1(S, \sigma)$ one has the duality identity

$$\int_{\mathbb{R}^d} f(x) \overline{E_S g(x)}\,dx = \int_S \widehat{f}(\xi) \overline{g(\xi)}\,d\sigma(\xi).$$

Consequently, for exponents $1 \le p, q \le \infty$ with Hölder conjugates $p', q'$, an a priori extension estimate $\|E_S g\|_{L^{p'}(\mathbb{R}^d)} \le C \|g\|_{L^{q'}(S, \sigma)}$ is equivalent to the restriction estimate $\|\widehat{f}|_S\|_{L^q(S, \sigma)} \le C \|f\|_{L^p(\mathbb{R}^d)}$. Canonical models are the unit sphere $\mathbb{S}^{d-1}$ and the truncated paraboloid $\mathbb{P}^{d-1} = \{(\xi', |\xi'|^2) : \xi' \in [-1, 1]^{d-1}\}$.

## Depends on

- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)
- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Proof depends on

None.

## Sources

- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*, Princeton University Press (1993), Ch. IX, §2, pp. 386–390, [DOI: 10.1515/9781400883929](https://doi.org/10.1515/9781400883929).
- T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, AMS CBMS 106 (2006), §1.2, [DOI: 10.1090/cbms/106](https://doi.org/10.1090/cbms/106).
