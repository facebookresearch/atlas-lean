# El Karoui linearization of inner-product kernel random matrices

In the proportional regime $n \asymp p$, a smooth inner-product kernel matrix $M_{ij} = f(\langle X_i, X_j \rangle / p)$ built from $X_i = \Sigma_p^{1/2} Y_i$ with i.i.d. entries having finite $(4 + \varepsilon)$-th moments concentrates in operator norm around a rank-one plus linear Gram plus scaled identity matrix.

Let $X_1, \dots, X_n \in \mathbb{R}^p$ be i.i.d. random vectors satisfying El Karoui's Theorem 2.1 hypotheses (a)–(f): $n \asymp p$ (both $n/p$ and $p/n$ bounded), $\Sigma_p \succeq 0$ has bounded operator norm $\|\Sigma_p\|_{\mathrm{op}} \le K$ and $\operatorname{Tr}(\Sigma_p) / p \to \tau_0 \in [0, \infty)$, $X_i = \Sigma_p^{1/2} Y_i$ where the coordinates of $Y_i$ are i.i.d. with mean $0$, variance $1$, and finite $(4 + \varepsilon)$-th absolute moment ($\mathbb{E}[|Y_i(k)|^{4 + \varepsilon}] < \infty$ for some $\varepsilon > 0$), and $f : \mathbb{R} \to \mathbb{R}$ is $C^1$ in a neighborhood of $\tau_0$ and $C^3$ in a neighborhood of $0$. Form $M_{ij} = f(\langle X_i, X_j \rangle / p)$.

Then (El Karoui Theorem 2.1) $M$ is asymptotically equivalent in operator norm to

$$
M_{\mathrm{lin}} = \left(f(0) + \frac{f''(0)}{2 p^2} \operatorname{Tr}(\Sigma_p^2)\right) \mathbf{1}_n \mathbf{1}_n^\top + f'(0) \frac{X X^\top}{p} + v_p I_n,
$$

where $v_p = f(\operatorname{Tr}(\Sigma_p)/p) - f(0) - f'(0) \operatorname{Tr}(\Sigma_p)/p$, meaning $\|M - M_{\mathrm{lin}}\|_{\mathrm{op}} \xrightarrow{\mathbb{P}} 0$. In particular, when $M_{\mathrm{lin}}$ has a limiting spectral distribution, the empirical spectral distribution of $M$ converges to that distribution in probability.

## Depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Stieltjes transforms and weak convergence](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)

## Proof depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Stieltjes transforms and weak convergence](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)

## Expansion

A complete expansion follows Theorem 2.1 of El Karoui (2010):

1. **Off-diagonal Taylor expansion.** Expand $f(\langle X_i, X_j \rangle / p)$ to third order around $0$ for $i \ne j$ using $(4 + \varepsilon)$-moment bounds on $\max_{i \ne j} |\langle X_i, X_j \rangle / p|$.
2. **Operator-norm control of the quadratic and cubic remainders.** Bound the operator norm of the Hadamard-squared matrix $((\langle X_i, X_j \rangle / p)^2 - p^{-2} \operatorname{Tr}(\Sigma_p^2))_{i \ne j}$ via moment/trace methods and show the cubic remainder vanishes in operator norm.
3. **Diagonal replacement.** Replace $f(\|X_i\|_2^2 / p)$ on the diagonal by $f(\tau_0)$ using uniform convergence of $\max_i |\|X_i\|_2^2 / p - \tau_0| \xrightarrow{\mathbb{P}} 0$.

## Sources

- N. El Karoui, *The spectrum of kernel random matrices*, The Annals of Statistics 38(1) (2010), 1–50, Theorem 2.1. <https://doi.org/10.1214/08-AOS648>
