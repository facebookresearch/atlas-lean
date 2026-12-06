# Exact recovery noise threshold for SE-Sync

Whenever the measurement perturbation matrix $\Delta\tilde Q = \tilde Q - \tilde Q_{\mathrm{noiseless}}$ has operator norm strictly below a positive threshold $\beta > 0$ depending on the noiseless problem data, the Shor semidefinite relaxation of SE-Sync is tight and its unique minimizer recovers a global maximum-likelihood $\mathrm{SE}(d)$ pose estimate.

Let $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ be a connected pose graph with ground-truth rotations $\underline{R} \in \mathrm{SO}(d)^n$ ($d \in \{2, 3\}$), noiseless translationally-eliminated data matrix $\tilde Q_{\mathrm{noiseless}} \succeq 0$ (whose nullspace is the $d$-dimensional global rotation subspace $\operatorname{range}(\underline{R}^\top)$, with smallest nonzero eigenvalue $\lambda_{d+1}(\tilde Q_{\mathrm{noiseless}}) > 0$), and noisy data matrix $\tilde Q = \tilde Q_{\mathrm{noiseless}} + \Delta\tilde Q$.

**Theorem (Rosen–Carlone–Bandeira–Leonard, 2019).** There exists a positive constant $\beta = \beta(\tilde Q_{\mathrm{noiseless}}) > 0$ such that whenever $\|\Delta\tilde Q\|_2 < \beta$:

1. **Exactness and uniqueness of the Shor SDP.** The Shor semidefinite relaxation has a unique global minimizer $Z^\star$, which has exact rank $d$ and factors as $Z^\star = (R^\star)^\top R^\star$ with $R^\star \in \mathrm{SO}(d)^n$.

2. **Maximum-likelihood recovery.** $R^\star$ is a minimizer of the rotation-only problem $\min_{R \in \mathrm{SO}(d)^n} \operatorname{tr}(\tilde Q R^\top R)$, so $(t^\star(R^\star), R^\star)$ is a maximum-likelihood estimate (Rosen et al., Theorem 1).

## Expansion

Derived here, not stated in the source: the maximum-likelihood estimate $(t^\star(R^\star), R^\star)$ is unique up to a global $\mathrm{SE}(d)$ gauge transformation; the source's Proposition 2 gives the uniqueness of $Z^\star$ only.

A modular breakdown into self-contained concept pages requires:

1. **Noiseless certificate spectral gap.** Prove that at zero noise ($\Delta\tilde Q = 0$), $\Lambda(\underline{R}) = 0$, $S(\underline{R}) = \tilde Q_{\mathrm{noiseless}} \succeq 0$, and the smallest eigenvalue of $S(\underline{R})$ orthogonal to $\operatorname{range}(\underline{R}^\top)$ equals the strictly positive spectral gap $\lambda_{d+1}(\tilde Q_{\mathrm{noiseless}}) > 0$.

2. **Local stability of the MLE under spectral perturbation.** Use the implicit function theorem and manifold perturbation bounds on $\mathrm{SO}(d)^n / \mathrm{SO}(d)$ to bound $\|R^\star - \underline{R}\|_F$ and $\|\Lambda(R^\star)\|_2$ continuously in $\|\Delta\tilde Q\|_2$.

3. **Weyl spectral perturbation of the certificate matrix.** Combine Weyl's eigenvalue inequality on $S(R^\star) = \tilde Q - \Lambda(R^\star)$ with the positive spectral gap at $\underline{R}$ to establish $\operatorname{corank}(S(R^\star)) = d$ and $S(R^\star) \succeq 0$ for $\|\Delta\tilde Q\|_2 < \beta$, forcing rank-$d$ uniqueness of $Z^\star$ (Rosen et al. 2019).

## Depends on

- [SE-Sync Shor semidefinite relaxation and global optimality certificate](se-sync-shor-semidefinite-relaxation-and-dual-certificate.md)

## Proof depends on

- [SE-Sync Shor semidefinite relaxation and global optimality certificate](se-sync-shor-semidefinite-relaxation-and-dual-certificate.md)

## Sources

- D. M. Rosen, L. Carlone, A. S. Bandeira, and J. J. Leonard, *SE-Sync: A Certifiably Correct Algorithm for Synchronization over the Special Euclidean Group*, International Journal of Robotics Research 38(2–3) (2019), 95–125, [doi:10.1177/0278364918784361](https://doi.org/10.1177/0278364918784361), exact recovery spectral noise threshold for SE-Sync.
