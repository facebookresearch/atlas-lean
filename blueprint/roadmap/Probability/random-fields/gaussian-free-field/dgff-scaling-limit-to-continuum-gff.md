# Scaling limit of the discrete Gaussian free field to the continuum GFF

On lattice approximations $D_\delta = D \cap \delta \mathbb{Z}^2$ of a bounded smooth planar domain $D$, the rescaled zero-boundary discrete GFF converges in finite-dimensional distributions as $\delta \downarrow 0$ to the continuum zero-boundary GFF on $D$.

Let $D \subset \mathbb{C}$ be a bounded planar domain with regular boundary, and for $\delta > 0$ let $D_\delta = D \cap \delta \mathbb{Z}^2$ with outer lattice boundary $\partial D_\delta$ at graph distance $\delta$ from $D_\delta$. Let $h_\delta$ be the zero-boundary discrete GFF on $D_\delta$ (with unit edge conductances on $\delta \mathbb{Z}^2$), extended piecewise constantly on $\delta$-squares as a random distribution on $D$. Then for every $k \ge 1$ and all test functions $\rho_1, \dots, \rho_k \in C_c^\infty(D)$, jointly in $(\rho_1, \dots, \rho_k)$,

$$
\sqrt{2\pi}\, h_\delta \xrightarrow{d} h \qquad (\delta \downarrow 0),
$$

where $h$ is the continuum zero-boundary GFF on $D$ normalized by $(f, g)_\nabla = \frac{1}{2\pi}\int_D \nabla f \cdot \nabla g\, dx$.

## Depends on

- [Green-function covariance of the discrete GFF](dgff-green-function-covariance.md)
- [Continuum zero-boundary Gaussian free field](continuum-gaussian-free-field.md)

## Proof depends on

- [Green-function covariance of the discrete GFF](dgff-green-function-covariance.md)
- [Continuum zero-boundary Gaussian free field](continuum-gaussian-free-field.md)

## Expansion

Break the scaling limit into three self-contained lemmas:
1. **Discrete Green-function convergence:** prove uniform convergence on compact subsets off the diagonal of the rescaled $\delta\mathbb{Z}^2$ Green's function $G_{D_\delta}(x, y)$ to $\frac{1}{2\pi} G_D(x, y)$ via the invariance principle for 2D simple random walk and the discrete potential kernel.
2. **Diagonal logarithmic bound:** control $G_{D_\delta}(x, x) \le C \log(1/\delta) + C'$ so integrated covariances $\iint \rho_1 G_{D_\delta} \rho_2$ converge to $\iint \rho_1 G_D \rho_2$ by dominated convergence.
3. **Finite-dimensional convergence:** the pairings are centered Gaussian vectors, so convergence of their covariances gives convergence in distribution.

## Sources

- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492); numbering as in arXiv:2404.16642v2, Chapter 1, Section 1.14, Theorem 1.64.
