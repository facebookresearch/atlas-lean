# Goodman's exact Beta null distribution for sample magnitude-squared coherence

Under independence of $K \ge 2$ circularly symmetric complex Gaussian eigencoefficient pairs, sample magnitude-squared coherence follows the exact $\operatorname{Beta}(1, K - 1)$ distribution, giving closed-form bias $1/K$ and significance threshold $1 - \alpha^{1/(K - 1)}$.

**Theorem (Goodman 1963; Carter–Knapp–Nuttall 1973).** Fix $K \ge 2$ and positive variances $\sigma_x^2, \sigma_y^2 > 0$. Suppose $J_x = (J_{x,0}, \dots, J_{x,K-1})^{\mathsf{T}} \sim \mathcal{CN}(0, \sigma_x^2 I_K)$ and $J_y = (J_{y,0}, \dots, J_{y,K-1})^{\mathsf{T}} \sim \mathcal{CN}(0, \sigma_y^2 I_K)$ are independent circularly symmetric complex Gaussian vectors (so the true coherence is $\gamma_{xy}^2 = 0$). Then the sample magnitude-squared coherence $\widehat{\gamma}_{xy}^2 = |\langle J_x, J_y \rangle|^2 / (\|J_x\|_2^2 \|J_y\|_2^2)$ (defined almost surely since $\mathbb{P}(J_x = 0) = \mathbb{P}(J_y = 0) = 0$) follows the exact $\operatorname{Beta}(1, K - 1)$ distribution on $[0, 1]$:

1. **Density and survival function:** For every $c \in [0, 1]$,

$$
f(c) = (K - 1)(1 - c)^{K - 2}, \qquad \mathbb{P}\bigl(\widehat{\gamma}_{xy}^2 \ge c\bigr) = (1 - c)^{K - 1}.
$$

2. **Exact null mean and level-$\alpha$ critical threshold:** $\mathbb{E}[\widehat{\gamma}_{xy}^2] = \frac{1}{K}$, and for every $\alpha \in (0, 1)$, the exact level-$\alpha$ upper critical value is

$$
c_\alpha = 1 - \alpha^{1 / (K - 1)}.
$$

**Proof sketch.** Rescaling $J_x, J_y$ does not alter $\widehat{\gamma}_{xy}^2$, so assume $\sigma_x = \sigma_y = 1$. Conditioning on $u = J_y / \|J_y\|_2 \in \mathbb{C}^K$ and choosing a unitary matrix $U \in U(K)$ with $U u = e_1$, unitary invariance of $\mathcal{CN}(0, I_K)$ shows that $z = U J_x \sim \mathcal{CN}(0, I_K)$ is independent of $u$, and $\widehat{\gamma}_{xy}^2 = |z_1|^2 / \sum_{k=1}^K |z_k|^2$. Since $|z_1|^2, \dots, |z_K|^2$ are i.i.d. $\operatorname{Exp}(1)$ (i.e. $\operatorname{Gamma}(1, 1)$), the ratio $E_1 / (E_1 + \sum_{k=2}^K E_k)$ has law $\operatorname{Beta}(1, K - 1)$, whose survival integral is $(1 - c)^{K - 1}$.

## Depends on

- [Multitaper magnitude-squared coherence estimator](magnitude-squared-coherence-estimator.md)
- [Integrals against the beta law](../../../Probability/distributions/continuous/beta-distribution/integral-beta-measure.md)

## Proof depends on

- [Multitaper magnitude-squared coherence estimator](magnitude-squared-coherence-estimator.md)
- [Integrals against the beta law](../../../Probability/distributions/continuous/beta-distribution/integral-beta-measure.md)

## Sources

- N. R. Goodman, "Statistical analysis based on a certain multivariate complex Gaussian distribution (an introduction)", *Annals of Mathematical Statistics* 34(1) (1963), 152–177, [doi:10.1214/aoms/1177704250](https://doi.org/10.1214/aoms/1177704250).
- G. C. Carter, C. H. Knapp and A. H. Nuttall, "Estimation of the magnitude-squared coherence function via overlapped fast Fourier transform processing", *IEEE Transactions on Audio and Electroacoustics* 21(4) (1973), 337–343, Equation (11), [doi:10.1109/TAU.1973.1162496](https://doi.org/10.1109/TAU.1973.1162496).
- M. R. Jarvis and P. P. Mitra, "Sampling properties of the spectrum and coherency of sequences of action potentials", *Neural Computation* 13(4) (2001), 717–749, Section 4.2, [doi:10.1162/089976601300014312](https://doi.org/10.1162/089976601300014312).
