# Fixed-kernel lower bound for high-dimensional spherical targets

For noiseless regression on the sphere $\mathbb{S}^{d-1}(\sqrt{d})$ with $n \le d^{\ell + 1 - \delta_d}$ samples, every estimator in the data span of a rotationally invariant inner-product kernel incurs prediction error at least $\|P_{>\ell} f_d\|_{L^2}^2 - o_p(1)$, limiting proportional-regime kernels ($\ell = 1$) to linear functions.

Let $\ell \ge 0$ be a fixed integer, let $\delta_d > 0$ satisfy $\delta_d^2 \log d \to \infty$ (for example any fixed $\delta > 0$), and assume $n \le d^{\ell + 1 - \delta_d}$. Let $\{f_d \in L^2(\mathbb{S}^{d-1}(\sqrt{d}))\}_{d \ge 1}$ be a sequence of targets, let $x_1, \dots, x_n \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}(\mathbb{S}^{d-1}(\sqrt{d}))$ with noiseless observations $y_i = f_d(x_i)$, and let $k_d(x, x') = h_d(\langle x, x' \rangle / d)$ be a rotationally invariant kernel with $h_d(\langle e_1, \cdot \rangle / \sqrt{d}) \in L^2(\mathbb{S}^{d-1}(\sqrt{d}))$. Define the minimum prediction error attainable in the data-spanned RKHS subspace by

$$
R_H(f_d, X) = \inf_{a \in \mathbb{R}^n} \mathbb{E}_x\left[\left(f_d(x) - \sum_{i=1}^n a_i \, k_d(x, x_i)\right)^2\right].
$$

Then (Ghorbani–Mei–Misiakiewicz–Montanari Theorem 3, Equation (17)) for every $\varepsilon > 0$, with probability tending to $1$ as $d \to \infty$,

$$
\Bigl|R_H(f_d, X) - R_H(P_{\le \ell} f_d, X) - \|P_{>\ell} f_d\|_{L^2}^2\Bigr| \le \varepsilon \|f_d\|_{L^2} \|P_{>\ell} f_d\|_{L^2},
$$

and in particular $R_H(f_d, X) \ge \|P_{>\ell} f_d\|_{L^2}^2 - \varepsilon \|f_d\|_{L^2} \|P_{>\ell} f_d\|_{L^2}$. Specializing to $\ell = 1$ ($n \le d^{2 - \delta}$, covering the proportional regime $n \asymp d$) shows that no rotationally invariant fixed kernel can beat the nonlinear energy $\|P_{>1} f_d\|_{L^2}^2$ (for a single-index target $f_d(x) = \sigma(\langle w, x \rangle)$ with $\|w\|_2 = 1$ and $d^{1 + \delta} \le n \le d^{2 - \delta}$, Section 3.3, Equation (23), gives $R_H(\sigma; X) = \|\sigma_{>1}\|_{L^2(\mathbb{R}, \gamma)}^2 + o_{d, \mathbb{P}}(1) \cdot \|\sigma\|_{L^2(\mathbb{R}, \gamma)}^2$, where $\sigma_{>1}$ is the projection of $\sigma$ orthogonal to polynomials of degree at most $1$ in $L^2(\mathbb{R}, \gamma)$).

## Depends on

- [Single-index regression model and link function](single-index-model-and-link-function.md)
- [Hermite expansion and information exponent of a link function](hermite-expansion-and-information-exponent.md)

## Proof depends on

- [Hermite expansion and information exponent of a link function](hermite-expansion-and-information-exponent.md)

## Sources

- B. Ghorbani, S. Mei, T. Misiakiewicz, and A. Montanari, *Linearized two-layers neural networks in high dimension*, The Annals of Statistics 49(2) (2021), 1029–1054, Theorem 3 (Equation (17)) and Section 3.3 (Equation (23)). <https://doi.org/10.1214/20-AOS1990>
- B. Ghorbani, S. Mei, T. Misiakiewicz, and A. Montanari, *Limitations of lazy training of two-layers neural network*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), 9108–9118, Theorem 1. <https://proceedings.neurips.cc/paper_files/paper/2019/hash/c133fb1bb634af68c5088f3438848bfd-Abstract.html>
