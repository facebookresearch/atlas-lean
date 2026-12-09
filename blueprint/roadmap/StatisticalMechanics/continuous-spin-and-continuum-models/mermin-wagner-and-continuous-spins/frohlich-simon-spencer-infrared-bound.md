# Fröhlich–Simon–Spencer infrared bound and long-range order in d >= 3

For the nearest-neighbor classical $O(N)$ ferromagnet on $\mathbb{Z}^d$ with $d \ge 3$, reflection positivity yields the infrared bound on Fourier spin modes and proves continuous symmetry breaking at sufficiently large $\beta$.

Let $d \ge 3$ and $N \ge 1$, and consider the zero-field nearest-neighbor classical $O(N)$ model on the periodic discrete torus $\mathbb{T}_L^d = (\mathbb{Z} / L\mathbb{Z})^d$ of even side length $L \ge 2$, with Hamiltonian $H_L(S) = -\sum_{\{x,y\}} S_x \cdot S_y$ and inverse temperature $\beta > 0$. For dual torus momenta $k \in \mathbb{T}_L^{*d} = (2\pi/L)\mathbb{Z}^d \cap (-\pi, \pi]^d$, define the lattice Fourier mode and dispersion

$$
\hat{S}(k) = |\mathbb{T}_L^d|^{-1/2} \sum_{x \in \mathbb{T}_L^d} e^{-i k \cdot x} S_x,
\qquad
E(k) = \sum_{j=1}^{d} (1 - \cos k_j).
$$

**Theorem (Fröhlich–Simon–Spencer, 1976).**

1. (Gaussian domination and infrared bound.) For every nonzero momentum $k \in \mathbb{T}_L^{*d} \setminus \{0\}$ and every $\beta > 0$,

$$
\langle \|\hat{S}(k)\|_2^2 \rangle_{\mathbb{T}_L^d; \beta} \le \frac{N}{2\beta E(k)}.
$$

2. (Long-range order in $d \ge 3$.) Because $E(k)^{-1}$ is integrable on $(-\pi, \pi]^d$ when $d \ge 3$, let $I_d = (2\pi)^{-d} \int_{(-\pi,\pi]^d} \frac{dk}{2 E(k)} < \infty$ (the Watson integral). Summing the infrared bound over $k \neq 0$ and using $\|S_0\|_2^2 = 1$ gives the uniform lower bound on the zero-mode susceptibility:

$$
\liminf_{L \to \infty} \frac{1}{|\mathbb{T}_L^d|} \sum_{x \in \mathbb{T}_L^d} \langle S_0 \cdot S_x \rangle_{\mathbb{T}_L^d; \beta} \ge 1 - \frac{N I_d}{\beta}.
$$

Therefore, for every $\beta > N I_d$, the classical $O(N)$ model on $\mathbb{Z}^d$ ($d \ge 3$) exhibits long-range order and non-unique symmetry-breaking infinite-volume Gibbs states (breaking continuous $O(N)$ rotational symmetry whenever $N \ge 2$). Where a Lee–Yang theorem is available, which Fröhlich, Simon and Spencer name for $N = 1, 2, 3$ in the paragraph after their Theorem 3.1, the bound transfers to the field-selected spontaneous magnetization

$$
m^*(\beta) := \lim_{h \downarrow 0} \langle S_0 \cdot \hat{e} \rangle_{\beta, h\hat{e}} \ge \sqrt{1 - \frac{N I_d}{\beta}} > 0.
$$

## Depends on

- [Classical O(N) spin model on Z^d](classical-on-lattice-spin-model.md): classical $O(N)$ spin model on $\mathbb{Z}^d$
- [Gibbs specifications and the general DLR equation](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md): infinite-volume Gibbs states breaking $O(N)$ symmetry

## Proof depends on

- [Classical O(N) spin model on Z^d](classical-on-lattice-spin-model.md): periodic torus nearest-neighbor Hamiltonian

## Expansion

Expand into: (1) reflection positivity of the periodic-torus $O(N)$ Gibbs measure across planes bisecting bonds; (2) the chessboard estimate and Gaussian domination inequality $Z_L(v) \le Z_L(0)$ for real gradient shifts $v$; (3) second-derivative extraction of the infrared bound $\langle |\hat{S}(k)|^2 \rangle \le N/(2\beta E(k))$; (4) finiteness of the $d \ge 3$ Watson integral $I_d$ and passage from torus zero-mode condensation to extremal symmetry-breaking DLR Gibbs states.

## Sources

- J. Fröhlich, B. Simon, and T. Spencer, "Infrared bounds, phase transitions and continuous symmetry breaking", *Communications in Mathematical Physics* 50 (1976), 79–95, Theorems 2.1 and 3.1, [doi:10.1007/BF01608557](https://doi.org/10.1007/BF01608557).
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 10, Theorems 10.14 and 10.17, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
