# Spatial binning loses Fisher information

This page compares two ways of recording a snapshot of particle positions for parameter inference. One records the exact positions, and the other records only the number of particles in each cell of a spatial partition. The page asks how the Fisher information of the binned counts compares with that of the point-process likelihood.

Let $\Omega \subset \mathbb{R}^d$ be an open domain with compact closure. Let a snapshot $\vec x = \{x_1, \dots, x_n\}$ be a Poisson point process on $\Omega$ with intensity $u(x;\theta)$, which depends on a scalar parameter $\theta$. This means that for disjoint Borel sets $A_1, \dots, A_K \subset \Omega$, the numbers $N(A_k)$ of points in $A_k$ are independent and $N(A_k) \sim \mathrm{Pois}\big(\int_{A_k} u(x;\theta)\,dx\big)$. Write $\partial_\theta u$ for the derivative of $u(x;\theta)$ in $\theta$. The point-process likelihood is

$$ L(\theta;\vec x) = \Big(\prod_{i=1}^{n} u(x_i;\theta)\Big)\, \exp\Big(-\int_\Omega u(x;\theta)\, dx\Big) , $$

and its information is $I_{\mathrm{unbin}}(\theta) = -\mathbb{E}_\theta\big[\partial_\theta^2 \log L(\theta;\vec x)\big]$. A partition $\{A_j\}_{j=1}^K$ of $\Omega$ is a family of non-overlapping sets whose union is $\Omega$. The binned Poisson counts are $N_j = N(A_j) \sim \mathrm{Pois}\big(\int_{A_j} u(x;\theta)\,dx\big)$, which are independent. Their log-likelihood is $\ell_{\mathrm{bin}}(\theta;\vec x)$, and their information is $I_{\mathrm{bin}}(\theta) = -\mathbb{E}_\theta\big[\partial_\theta^2 \ell_{\mathrm{bin}}(\theta;\vec x)\big]$.

**Proposition.** For any partition $\{A_j\}$ of $\Omega$ and a scalar parameter $\theta$, the information of the binned Poisson counts satisfies
$$ I_{\mathrm{bin}}(\theta) = \sum_j \frac{\big(\int_{A_j} \partial_\theta u\, dx\big)^2}{\int_{A_j} u\, dx} \le \int_\Omega \frac{(\partial_\theta u)^2}{u}\, dx = I_{\mathrm{unbin}}(\theta) . $$

## Depends on

- [Fisher information of a Poisson point process](fisher-information-of-a-poisson-point-process.md)

## Proof depends on

- [Fisher information of a Poisson point process](fisher-information-of-a-poisson-point-process.md)

## Expansion

Bin by bin, the information inequality is the Cauchy–Schwarz inequality $\big(\int_A \partial_\theta u\big)^2 = \big(\int_A (\partial_\theta u/\sqrt u)\sqrt u\big)^2 \le \int_A (\partial_\theta u)^2/u \cdot \int_A u$.

## Sources

- Christopher E. Miles, Scott A. McKinley, Fangyuan Ding, Richard B. Lehoucq, "Inferring Stochastic Rates from Heterogeneous Snapshots of Particle Positions", Bulletin of Mathematical Biology 86 (2024), 74, <https://doi.org/10.1007/s11538-024-01301-4>. Published version of arXiv:2311.04880, cited next; locators there refer to the arXiv version.
- C. E. Miles, S. A. McKinley, F. Ding, R. B. Lehoucq, "Inferring stochastic rates from heterogeneous snapshots of particle positions", arXiv:2311.04880 (2023), Section 4.4 (Proposition 4.3). <https://doi.org/10.48550/arXiv.2311.04880>
