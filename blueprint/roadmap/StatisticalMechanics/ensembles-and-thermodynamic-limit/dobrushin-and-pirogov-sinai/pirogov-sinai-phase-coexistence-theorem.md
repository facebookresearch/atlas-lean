# Pirogov–Sinai theorem on low-temperature phase coexistence

For a finite-spin lattice model in $d \ge 2$ with finitely many periodic ground states satisfying the Peierls contour condition, Pirogov–Sinai theory constructs extremal periodic Gibbs phases and maps the complete low-temperature phase diagram without requiring global spin symmetry.

Let $d \ge 2$ and let $E$ be a finite single-spin space. Let $\Phi^{(0)}$ be a translation-invariant finite-range interaction on $\Omega = E^{\mathbb{Z}^d}$ having a finite set of periodic ground states $\mathcal{G}_0 = \{\omega^{(1)}, \dots, \omega^{(r)}\}$ ($r \ge 2$) of equal specific energy $e_0$, and suppose $\Phi^{(0)}$ satisfies the *Peierls condition* with constant $\tau > 0$: for every configuration $\omega$ agreeing with $\omega^{(q)}$ outside a finite set, its relative energy above $\omega^{(q)}$ is at least $\tau$ times the number of incorrect cubes (sites whose neighborhood fails to match any ground state $\omega^{(m)}$, whose connected components form the contours).

Let $\Phi(\lambda) = \Phi^{(0)} + \sum_{a=1}^{r-1} \lambda_a \Phi^{(a)}$ be a smooth finite-range $(r - 1)$-parameter perturbation, with every $\Phi^{(a)}$ periodic under a common sublattice of translations (in particular, translation-invariant perturbations), removing the ground-state degeneracy linearly (the matrix of ground-state energy densities $e_q(\lambda) - e_r(\lambda)$ has nonvanishing Jacobian at $\lambda = 0$).

**Theorem (Pirogov–Sinai, 1975–1976).** There exists $\beta_0 < \infty$ and a neighborhood $U \subset \mathbb{R}^{r-1}$ of $0$ such that for every $\beta \ge \beta_0$:

1. There exist real-valued *metastable free energies* $f_1(\beta, \lambda), \dots, f_r(\beta, \lambda)$ such that the ground state $q$ is *stable* at $(\beta, \lambda)$ precisely when $f_q(\beta, \lambda) = \min_{1 \le m \le r} f_m(\beta, \lambda)$.
2. For each stable phase $q$, the finite-volume Gibbs measures with $\omega^{(q)}$-boundary conditions converge weakly as $\Lambda \uparrow \mathbb{Z}^d$ to an extremal periodic Gibbs measure $\mu^{(q)}_{\beta,\lambda} \in \mathcal{G}(\gamma_{\beta,\lambda})$ that is a small perturbation of $\omega^{(q)}$ (local excitation probability $O(e^{-c\beta\tau})$).
3. In particular, there exists a unique coexistence point $\lambda^*(\beta) \in U$ (with $\lambda^*(\beta) \to 0$ as $\beta \to \infty$) where all $r$ phases coexist simultaneously ($f_1 = \cdots = f_r$), and smooth lower-dimensional coexistence manifolds separating the single-phase regions, homeomorphic to the zero-temperature phase diagram.

## Depends on

- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): general lattice Gibbs specifications and DLR states $\mathcal{G}(\gamma)$
- [Peierls series](../../gibbs-states-and-phase-transitions/peierls-argument-for-the-ising-model/the-peierls-argument-contour-sums-and-the-long-r/peierls-bound.md): Peierls contour-sum convergence bound for exponential contour weights

## Proof depends on

- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): finite-volume boundary-conditioned Gibbs measures and weak limits
- [Peierls series](../../gibbs-states-and-phase-transitions/peierls-argument-for-the-ising-model/the-peierls-argument-contour-sums-and-the-long-r/peierls-bound.md): convergence of the contour series with exponential weight decay

## Expansion

Decompose Pirogov–Sinai theory into four formalizable stages: (1) geometric contour decomposition of finite-range $r$-state lattice models with exterior and interior boundary labels and the Peierls condition; (2) contour models with parameters, Kotecký–Preiss cluster expansion for truncated (damped) contour weights, and existence of metastable free energies $f_q$; (3) equivalence of the original $q$-boundary partition function with a convergent pure contour model whenever $f_q = \min_m f_m$; (4) Brouwer/contraction fixed-point theorem in $\lambda \in U$ proving existence and uniqueness of the $r$-phase coexistence point $\lambda^*(\beta)$ and extremality of the resulting phases.

## Sources

- S. A. Pirogov and Ya. G. Sinai, "Phase diagrams of classical lattice systems", *Theoretical and Mathematical Physics* 25 (1975), 1185–1192, [doi:10.1007/BF01040127](https://doi.org/10.1007/BF01040127); Part II, 26 (1976), 39–49, [doi:10.1007/BF01038255](https://doi.org/10.1007/BF01038255).
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 7, Theorem 7.16, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
- M. Zahradník, "An alternate version of Pirogov–Sinai theory", *Communications in Mathematical Physics* 93 (1984), 559–581, [doi:10.1007/BF01212295](https://doi.org/10.1007/BF01212295).
