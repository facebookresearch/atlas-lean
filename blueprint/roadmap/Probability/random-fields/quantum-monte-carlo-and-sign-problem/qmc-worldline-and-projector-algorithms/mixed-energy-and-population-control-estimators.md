# Mixed energy estimator exactness and population-control bias

Hermiticity of $H$ makes the mixed ground-state energy estimator $\langle \psi_T | H | \psi_0 \rangle / \langle \psi_T | \psi_0 \rangle$ exact for any trial state with nonzero overlap, while finite-population resampling of $N_w$ interacting walkers introduces an $O(1/N_w)$ population-control bias.

Let $H = H^\dagger$ be a Hermitian operator with real ground eigenstate $\psi_0$ of eigenvalue $E_0$, and let $\psi_T$ be a real trial state in the domain of $H$ that is sign-matched to $\psi_0$ ($\psi_T(x) \psi_0(x) \ge 0$ everywhere, $\psi_T(x) \ne 0$ on $\operatorname{supp}(\psi_0)$, and $\langle \psi_T | \psi_0 \rangle > 0$).

1. (Exactness of the mixed energy estimator) Defining the mixed probability measure $f_0(x) = \psi_T(x) \psi_0(x) / \langle \psi_T | \psi_0 \rangle$ and local energy $E_L(x) = (H \psi_T)(x) / \psi_T(x)$, the expectation of $E_L$ under $f_0$ is exact:

$$
\mathbb{E}_{f_0}[E_L] = \frac{\int \psi_0(x) (H \psi_T)(x) \, dx}{\int \psi_T(x) \psi_0(x) \, dx} = \frac{\langle \psi_T | H | \psi_0 \rangle}{\langle \psi_T | \psi_0 \rangle} = E_0.
$$

2. (Population-control bias) For an interacting $N_w$-walker normalized Feynman–Kac particle system with multinomial resampling at fixed walker count $N_w$, under bounded positive potential ratios and uniform mixing of the underlying Markov transition kernel, the normalized empirical estimator $\widehat{E}_{N_w, n}$ of the time-$n$ Feynman–Kac expectation has bias $O(1 / N_w)$ uniformly in the propagation time $n$ (and hence $O(1/N_w)$ stationary population-control bias as $n \to \infty$).

## Proof sketch

Part 1 follows directly from self-adjointness of $H$: $\langle H\psi_T | \psi_0 \rangle = \langle \psi_T | H \psi_0 \rangle = E_0 \langle \psi_T | \psi_0 \rangle$, and dividing by $\langle \psi_T | \psi_0 \rangle > 0$ yields $E_0$. Part 2 follows from Del Moral's uniform-in-time $L^p$ and bias estimates for normalized interacting Feynman–Kac particle measures (while the unnormalized particle measure is unbiased at every $N_w$, normalization introduces a leading $O(1/N_w)$ ratio covariance bias).

## Depends on

- [Importance-sampled diffusion Monte Carlo transformation](importance-sampled-diffusion-monte-carlo.md)
- [Importance-sampling estimate](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/is-estimate.md)

## Proof depends on

- [Importance-sampled diffusion Monte Carlo transformation](importance-sampled-diffusion-monte-carlo.md)
- [Feynman–Kac branching random walk representation for diffusion Monte Carlo](feynman-kac-branching-random-walk-for-dmc.md)

## Sources

- C. J. Umrigar, M. P. Nightingale, and K. J. Runge, *A diffusion Monte Carlo algorithm with very small time-step errors*, Journal of Chemical Physics 99(4) (1993), 2865–2890, §II, [DOI:10.1063/1.465195](https://doi.org/10.1063/1.465195).
- P. Del Moral, *Feynman–Kac Formulae: Genealogical and Interacting Particle Systems with Applications*, Springer (2004), Chapter 7, §7.4 (Theorem 7.4.3), [DOI:10.1007/978-1-4684-9393-1](https://doi.org/10.1007/978-1-4684-9393-1).
- F. Cérou, P. Del Moral, and A. Guyader, *A nonasymptotic theorem for unnormalized Feynman–Kac particle models*, Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 47(3) (2011), 629–649, Theorem 1.1, [DOI:10.1214/10-AIHP358](https://doi.org/10.1214/10-AIHP358).
