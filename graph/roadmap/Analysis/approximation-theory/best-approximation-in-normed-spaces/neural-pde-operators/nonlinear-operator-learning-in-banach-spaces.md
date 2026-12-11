# Nonlinear operator learning in Banach spaces

Operator learning seeks to approximate a nonlinear mapping $\mathcal{G}^\dagger : \mathcal{X} \to \mathcal{Y}$ between infinite-dimensional Banach function spaces (such as PDE coefficient-to-solution or initial-to-final-state maps), measuring approximation accuracy either uniformly over compact sets $K \subset \mathcal{X}$ or in Bochner $L^2(\mu; \mathcal{Y})$.

Let $D \subset \mathbb{R}^d$ and $D' \subset \mathbb{R}^{d'}$ be bounded domains (or periodic tori), and let $\mathcal{X}$ and $\mathcal{Y}$ be real Banach spaces of functions on $D$ and $D'$ respectively (for instance, $C(\overline{D})$, $L^p(D)$, or Sobolev spaces $H^s(D)$). Let $\mathcal{G}^\dagger : \mathcal{A} \to \mathcal{Y}$ (on $\mathcal{A} \subseteq \mathcal{X}$) be a continuous (or Borel measurable) target nonlinear operator.

**(1) Uniform approximation error on compact sets.** Given a compact subset $K \subset \mathcal{A}$ and a candidate operator $\mathcal{G} : \mathcal{A} \to \mathcal{Y}$, the worst-case approximation error is

$$
\operatorname{Err}_{\sup}(\mathcal{G}; K) = \sup_{u \in K} \bigl\| \mathcal{G}^\dagger(u) - \mathcal{G}(u) \bigr\|_{\mathcal{Y}}.
$$

**(2) Bochner $L^2(\mu)$ approximation error.** Given a Borel probability measure $\mu$ supported on $\mathcal{A}$ with finite second moment $\int_{\mathcal{X}} \|\mathcal{G}^\dagger(u)\|^2\,d\mu(u) < \infty$, the root-mean-square operator approximation error is

$$
\operatorname{Err}_{L^2(\mu)}(\mathcal{G}) = \left( \int_{\mathcal{X}} \bigl\| \mathcal{G}^\dagger(u) - \mathcal{G}(u) \bigr\|_{\mathcal{Y}}^2 \,d\mu(u) \right)^{1/2}.
$$

**(3) Discretization-invariant parametric operator family.** A parameterized family $\{\mathcal{G}_\theta : \theta \in \Theta\}$ ($\Theta \subseteq \mathbb{R}^P$) of maps from $\mathcal{X}$ to $\mathcal{Y}$ is discretization-invariant when it admits finite-dimensional evaluations on arbitrary mesh refinements of $D$ and $D'$ that converge consistently to the continuous operator as the mesh refines (Kovachki et al. 2023, Sections 2.3 and 9.2, Definitions 3 and 4).

## Depends on

None.

## Proof depends on

None.

## Sources

- [N. Kovachki, Z. Li, B. Liu, K. Azizzadenesheli, K. Bhattacharya, A. Stuart and A. Anandkumar, *Neural Operator: Learning Maps Between Function Spaces With Applications to PDEs*, J. Mach. Learn. Res. 24(89) (2023), 1–97](https://jmlr.org/papers/v24/21-1524.html), Section 2.2.
- [S. Lanthaler, S. Mishra and G. E. Karniadakis, *Error estimates for DeepONets: a deep learning framework in infinite dimensions*, Trans. Math. Appl. 6(1) (2022), tnac001](https://doi.org/10.1093/imatrm/tnac001), Section 2.
