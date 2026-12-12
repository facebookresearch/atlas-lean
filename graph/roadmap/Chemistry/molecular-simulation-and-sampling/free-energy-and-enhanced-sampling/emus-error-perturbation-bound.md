# Eigenvector Method for Umbrella Sampling and Its Perturbation Bounds

In the eigenvector method for umbrella sampling, the window normalization constants form the left stationary vector of a stochastic overlap matrix, and perturbation theory for stationary vectors gives their asymptotic error in terms of window autocorrelations and a group inverse.

Let $\pi$ be a probability density on a measurable space $(X,m)$ and let $\psi_1,\dots,\psi_L:X\to[0,\infty)$ be measurable bias functions with $\sum_k\psi_k>0$ $\pi$-almost everywhere. Put $z_i=\int\psi_i\pi\,dm$, assume $z_i>0$, and let $\pi_i=\psi_i\pi/z_i$ be the window densities. Define $Y(x)\in\mathbb{R}^L$ by $Y_j=\psi_j/\sum_k\psi_k$ and the overlap matrix $F_{ij}=\mathbb{E}_{\pi_i}[Y_j]$.

(a) $F$ is row-stochastic and $\sum_iz_iF_{ij}=z_j$ for all $j$. If $F$ is irreducible, the normalized vector $\bar z=z/\sum_kz_k$ is its unique stationary distribution, and for any $g\in L^1(\pi)$

$$
\mathbb{E}_\pi[g]=\frac{\sum_iz_i\,\mathbb{E}_{\pi_i}\big[g/\textstyle\sum_k\psi_k\big]}{\sum_iz_i\,\mathbb{E}_{\pi_i}\big[1/\textstyle\sum_k\psi_k\big]} .
$$

(b) For window $i$ let $X^i_1,X^i_2,\dots$ be a stationary ergodic Markov chain with invariant law $\pi_i$, independent across windows, such that $\frac{1}{\sqrt n}\sum_{t\le n}(Y(X^i_t)-F_{i\cdot})$ converges in distribution to $\mathcal{N}(0,\Sigma_i)$, with $\Sigma_i=\sum_{t\in\mathbb{Z}}\operatorname{Cov}\big(Y(X^i_0),Y(X^i_t)\big)$ the integrated autocovariance matrix. Use $N_i=\lceil\kappa_iN\rceil$ samples in window $i$ with $\kappa_i>0$, let $\hat F$ be the matrix of window sample means of $Y$, and let $\hat z$ be its stationary distribution (well defined with probability tending to one). If $F$ is irreducible, then as $N\to\infty$

$$
\sqrt N\,(\hat z-\bar z)\Rightarrow\mathcal{N}\Big(0,\ \sum_{i=1}^L\frac{\bar z_i^2}{\kappa_i}\,\big((I-F)^{\#}\big)^{\top}\Sigma_i\,(I-F)^{\#}\Big),
$$

where $(I-F)^{\#}$ is the group inverse of $I-F$. The $i$-th summand is the contribution of window $i$, so the windows with the largest $\bar z_i^2\kappa_i^{-1}\|((I-F)^{\#})^{\top}\Sigma_i(I-F)^{\#}\|$ dominate the error.

## Context

Umbrella sampling with many windows is a standard way to compute free-energy profiles; the eigenvector formulation turns the stitching of windows into a stationary-distribution problem, which gives computable error bars and tells practitioners which windows to sample longer.

## Depends on

None.

## Proof depends on

None.

## Expansion

Row sums of $F$ equal $\mathbb{E}_{\pi_i}[\sum_jY_j]=1$, and $\sum_iz_iF_{ij}=\int\pi\psi_j\,dm=z_j$ by Fubini; the averaging formula follows from $\sum_iz_i\pi_i/\sum_k\psi_k=\pi$. Uniqueness of the stationary vector is the Perron-Frobenius theorem for irreducible stochastic matrices. For (b), entries with $F_{ij}=0$ satisfy $\hat F_{ij}=0$ almost surely and positive entries become positive eventually, so $\hat F$ is irreducible with probability tending to one; the exact perturbation identity $\hat z-\bar z=\hat z(\hat F-F)(I-F)^{\#}$ for stationary vectors (Meyer) and the independent window central limit theorems then give the result by the delta method. The prerequisites are Perron-Frobenius theory, existence and properties of the group inverse of $I-F$ for irreducible stochastic $F$, the Markov chain central limit theorem, and Slutsky's lemma.

## Sources

- E. H. Thiede, B. Van Koten, J. Weare, A. R. Dinner, Eigenvector method for umbrella sampling enables error analysis, J. Chem. Phys. 145 (2016) 084115. [doi:10.1063/1.4960649](https://doi.org/10.1063/1.4960649)
- A. R. Dinner, E. H. Thiede, B. Van Koten, J. Weare, Stratification as a general variance reduction method for Markov chain Monte Carlo, SIAM/ASA J. Uncertain. Quantif. 8 (2020) 1139-1188. [doi:10.1137/18M122964X](https://doi.org/10.1137/18M122964X)
