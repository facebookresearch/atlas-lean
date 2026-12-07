# Modified second-moment and ballot-barrier method for log-correlated maxima

Decomposing a 1D log-correlated field across $n = \lfloor \log_2 N \rfloor$ logarithmic scales and restricting high-point counts to paths below a linear-plus-curved ballot barrier yields matching first- and second-moment bounds that capture the $\log N - \frac{3}{4}\log\log N$ maximum scale.

Let $U_N$ be Haar-distributed on $U(N)$ ($N \ge 4$, $n := \lfloor \log_2 N \rfloor$), and decompose the Fourier expansion of $X_N^{\mathrm{CUE}}(\theta) = \log|\det(I - e^{-i\theta} U_N)|$ into dyadic frequency blocks $Y_k(\theta) := -\operatorname{Re} \sum_{2^{k-1} \le j < 2^k} \frac{\operatorname{tr}(U_N^j)}{j} e^{-ij\theta}$ ($1 \le k \le n$), with partial sums $S_k(\theta) := \sum_{m=1}^k Y_m(\theta)$ on a uniform mesh $I_N \subset [0, 2\pi)$ of $N$ points. Set $m_N := \log N - \frac{3}{4}\log\log N$ and define the barrier-restricted high-point count

$$
Z_N(y) := \sum_{\theta \in I_N} \mathbf{1}_{\{S_n(\theta) \ge m_N + y\}}\, \mathbf{1}_{\mathcal{B}_N(\theta)},
$$

where the ballot-barrier event $\mathcal{B}_N(\theta)$ restricts $S_k(\theta) \le \frac{k}{n} m_N + L_k$ for $1 \le k \le n$ with a concave logarithmic envelope $L_k$ (having $L_0, L_n = O(1)$).

1. **Barrier first-moment upper bound:** For every $y \ge 1$, the unconstrained Gaussian density factor $O(n^{-1/2})$ multiplied by the Brownian-bridge ballot probability $O(n^{-1})$ cancels the $n^{3/2} = (\log N)^{3/2}$ boost from the $-\frac{3}{4}\log\log N$ centering, giving

    $$
    \mathbb{P}\!\left(\max_{\theta \in I_N} S_n(\theta) \ge m_N + y\right) \le C y e^{-2y}.
    $$

2. **Paley–Zygmund modified second-moment lower bound:** On the barrier event, overlapping pairs $(\theta, \phi) \in I_N^2$ branching at scale $k_0 = \lfloor \log_2(1/|\theta - \phi|) \rfloor$ are suppressed by the barrier constraint, yielding $\mathbb{E}[Z_N(y)^2] \le C (\mathbb{E}[Z_N(y)])^2$ uniformly in $N$ for fixed $y$, hence $\mathbb{P}(Z_N(y) \ge 1) \ge c_1 > 0$ by the Paley–Zygmund inequality (upgraded to probability $1 - \varepsilon$ by conditioning on the first coarse scales $\mathcal{F}_{k_0}$, given which the fine-scale contributions on $K(\varepsilon)$ well-separated arcs are asymptotically independent).

## Depends on

- [Log-correlated Gaussian field](../../../random-fields/gaussian-multiplicative-chaos/log-correlated-gaussian-field.md)
- [Branching random walk and the critical derivative martingale](branching-random-walk-and-derivative-martingale.md)
- [CUE log-characteristic polynomial converges to a 1D log-correlated Gaussian field](cue-log-characteristic-polynomial-log-correlated-limit.md)

## Proof depends on

- [Log-correlated Gaussian field](../../../random-fields/gaussian-multiplicative-chaos/log-correlated-gaussian-field.md)
- [Branching random walk and the critical derivative martingale](branching-random-walk-and-derivative-martingale.md)
- [Bramson–Aïdékon convergence of the branching random walk extremum](bramson-aidekon-maximum-of-branching-random-walk.md)
- [Fisher–Hartwig Toeplitz determinant asymptotics for CUE characteristic polynomials](fisher-hartwig-toeplitz-asymptotics-for-cue-moments.md)

## Expansion

Decompose the multi-scale barrier proof into three technical components following Arguin–Belius–Bourgade (2017) and Paquette–Zeitouni (2018):

1. **Gaussian comparison for dyadic frequency blocks:** establish uniform joint exponential-moment / cumulant bounds for $(Y_1(\theta), \dots, Y_n(\theta))$ and pairs $(Y_k(\theta), Y_k(\phi))$ via Toeplitz / Fisher–Hartwig or exact CUE trace identities.
2. **Discrete ballot-theorem upper bound:** estimate the probability that a random walk conditioned to reach $m_N + y$ stays below the linear-plus-concave barrier $\frac{k}{n} m_N + L_k$, obtaining the exact $O(n^{-3/2})$ factor.
3. **Pairwise branching second-moment sum:** sum the barrier-restricted two-point probability over branching scales $1 \le k_0 \le n$ to prove $\mathbb{E}[Z_N(y)^2] \le C (\mathbb{E}[Z_N(y)])^2$ and condition on the coarse scales $\mathcal{F}_{k_0}$ so the fine-scale counts on $K$ well-separated arcs decouple asymptotically.

## Sources

- L.-P. Arguin, D. Belius, and P. Bourgade, *Maximum of the characteristic polynomial of random unitary matrices*, Comm. Math. Phys. 349 (2017), no. 2, 703–751, [DOI](https://doi.org/10.1007/s00220-016-2740-6), Section 2 and Section 4.
- E. Paquette and O. Zeitouni, *The maximum of the CUE field*, Int. Math. Res. Not. IMRN 2018 (2018), no. 16, 5028–5119, [DOI](https://doi.org/10.1093/imrn/rnx033), Section 2 and Section 4.
