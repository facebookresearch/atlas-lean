# Bartlett cross-spectral density and asymptotic overdispersion of linear Hawkes spike trains

The second-order spike-train spectrum of a stationary linear Hawkes network has an exact matrix factorization in terms of the Fourier-transformed excitation kernel, proving strictly super-Poissonian asymptotic spike-count variance in univariate self-exciting neurons with branching ratio $\alpha > 0$.

**Theorem.** Let $N$ be a stationary $d$-variate linear Hawkes process with $\rho(G) < 1$, mean rate vector $r = (I_d - G)^{-1}\mu$, and diagonal rate matrix $D = \operatorname{diag}(r_1, \dots, r_d)$. Denote the kernel Fourier transform by

$$
\widehat{\Phi}(\omega) = \int_0^\infty e^{-i\omega u}\, \Phi(u)\, du \qquad (\omega \in \mathbb{R}).
$$

1. For every $\omega \in \mathbb{R}$, the spectral radius of $\widehat{\Phi}(\omega)$ is at most $\rho(G) < 1$, so $I_d - \widehat{\Phi}(\omega)$ is invertible, and the Bartlett cross-spectral density matrix of $N$ is

    $$
    S(\omega) = \bigl(I_d - \widehat{\Phi}(\omega)\bigr)^{-1} D \bigl(I_d - \widehat{\Phi}(-\omega)^\top\bigr)^{-1}.
    $$

2. In particular, at $\omega = 0$, the asymptotic spike-count covariance matrix per unit time is $S(0) = (I_d - G)^{-1} D (I_d - G^\top)^{-1}$ (i.e. $\lim_{T \to \infty} T^{-1}\operatorname{Cov}(N_T)$). For a univariate self-exciting Hawkes neuron ($d = 1$) with branching ratio $\alpha = \int_0^\infty \phi(u)\, du \in [0, 1)$, the asymptotic Fano factor is

    $$
    \lim_{T \to \infty} \frac{\operatorname{Var}(N_T)}{\mathbb{E}[N_T]} = \frac{1}{(1 - \alpha)^2} \ge 1,
    $$

    with strict inequality whenever $\alpha > 0$.

**Derivation.** Taking the Fourier transform of the Hawkes–Yule–Walker integral equation for the covariance density $c(\tau) = \Phi(\tau) D + (\Phi * c)(\tau)$ ($\tau > 0$) and applying Wiener–Hopf factorization using the causality of $\Phi$ (supported on $(0, \infty)$) and $\rho(\widehat{\Phi}(\omega)) \le \rho(G) < 1$ (since $|\widehat{\Phi}_{ij}(\omega)| \le G_{ij}$) yields $S(\omega)$. Evaluating $S(0)/r$ at $d = 1$ gives $(1 - \alpha)^{-2}$.

## Depends on

- [Spectral-radius stationarity criterion and mean rates of linear Hawkes processes](hawkes-spectral-radius-stationarity-criterion.md)

## Proof depends on

- [Spectral-radius stationarity criterion and mean rates of linear Hawkes processes](hawkes-spectral-radius-stationarity-criterion.md)

## Sources

- A. G. Hawkes, "Spectra of some self-exciting and mutually exciting point processes," *Biometrika* 58(1) (1971), 83–90, Eq. (17). <https://doi.org/10.1093/biomet/58.1.83>
- S. Jovanović, J. Hertz, and S. Rotter, "Cumulants of Hawkes point processes," *Physical Review E* 91(4) (2015), 042802. <https://doi.org/10.1103/PhysRevE.91.042802>
