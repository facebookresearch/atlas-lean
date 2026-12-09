# Central differential privacy minimax risk for low-dimensional mean estimation

Under central $(\varepsilon, \delta)$-differential privacy with $0 < \varepsilon < 1$ and $n^{-1} e^{-n\varepsilon} < \delta < n^{-(1+\omega)}$, the minimax squared $\ell_2$ risk for $d$-dimensional coordinatewise sub-Gaussian mean estimation is $\Omega(\sigma^2(d / n + d^2 \log(1/\delta) / (n^2 \varepsilon^2)))$ and is matched up to $\log n$ by truncated Gaussian averaging.

Let $d \ge 1$, $n \ge 1$, $\sigma > 0$, and let $\mathcal{P}(d, \sigma, \Theta)$ denote the class of $d$-dimensional coordinatewise $\sigma$-sub-Gaussian distributions with mean $\mu = \mathbb{E}_P[X] \in \Theta = \{\mu \in \mathbb{R}^d : \|\mu\|_\infty < c\}$ (with bounded mean constant $c = O(\sigma)$). Let $\mathcal{M}_{\varepsilon, \delta}$ denote the class of centrally $(\varepsilon, \delta)$-differentially private estimators under single-record replacement adjacency on $(\mathbb{R}^d)^n$.

1. **Minimax lower bound (Cai, Wang, and Zhang 2021, Theorem 3.1).** Suppose $0 < \varepsilon < 1$, $n^{-1} \exp(-n\varepsilon) < \delta < n^{-(1+\omega)}$ for some fixed constant $\omega > 0$ with $\log(\delta) / \log(n)$ non-increasing in $n$, $d / \log(1/\delta) \gtrsim 1$, and $n \gtrsim \sqrt{d \log(1/\delta)} / \varepsilon$. Then

$$
\inf_{M \in \mathcal{M}_{\varepsilon, \delta}} \sup_{P \in \mathcal{P}(d, \sigma, \Theta)} \mathbb{E}_P\bigl[\|M(X_{1:n}) - \mu(P)\|_2^2\bigr] \gtrsim \sigma^2 \left(\frac{d}{n} + \frac{d^2 \log(1/\delta)}{n^2 \varepsilon^2}\right).
$$

2. **Matching upper bound (Theorem 3.2, Algorithm 1).** Truncating each coordinate at level $R > 0$ to form $\bar{X}_R$ and adding centered Gaussian noise $\mathbf{w} \sim \mathcal{N}_d(0, \frac{4 R^2 d \log(1/\delta)}{n^2 \varepsilon^2} I_d)$ yields an $(\varepsilon, \delta)$-differentially private estimator $\hat{\mu} = \bar{X}_R + \mathbf{w}$ satisfying:
   - if $\|X\|_\infty < T < \infty$ almost surely, setting $R = T$ yields $\mathbb{E}\|\hat{\mu} - \mu\|_2^2 \lesssim \sigma^2(d / n + d^2 \log(1/\delta) / (n^2 \varepsilon^2))$;
   - otherwise, setting $R = K \sigma \sqrt{\log n}$ for a sufficiently large constant $K$ yields $\mathbb{E}\|\hat{\mu} - \mu\|_2^2 \lesssim \sigma^2(d / n + d^2 \log(1/\delta) \log n / (n^2 \varepsilon^2))$.

## Depends on

- [Differential privacy](../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md)
- [The Gaussian mechanism](../../../../ComputerScience/cryptography/differential-privacy/gaussian-mechanism-differentially-privat.md)
- [Packing lower bound for pure differential privacy](../../../../ComputerScience/cryptography/differential-privacy/packing-lower-bound-for-pure-differential.md)
- [Packing lower bound for approximate differential privacy](../../../../ComputerScience/cryptography/differential-privacy-lower-bounds/packing-bound-approximate-dp.md)
- [Fingerprinting lemma for estimating a random coin bias](../../../../ComputerScience/cryptography/privacy-accounting-lower-bounds-and-private-learning/fingerprinting-lower-bounds-and-adaptive-data-analysis/fingerprinting-lemma.md)

## Proof depends on

- [The Gaussian mechanism](../../../../ComputerScience/cryptography/differential-privacy/gaussian-mechanism-differentially-privat.md)
- [Packing lower bound for pure differential privacy](../../../../ComputerScience/cryptography/differential-privacy/packing-lower-bound-for-pure-differential.md)
- [Packing lower bound for approximate differential privacy](../../../../ComputerScience/cryptography/differential-privacy-lower-bounds/packing-bound-approximate-dp.md)
- [Fingerprinting lemma for estimating a random coin bias](../../../../ComputerScience/cryptography/privacy-accounting-lower-bounds-and-private-learning/fingerprinting-lower-bounds-and-adaptive-data-analysis/fingerprinting-lemma.md)

## Sources

- T. T. Cai, Y. Wang, and L. Zhang, *The cost of privacy: Optimal rates of convergence for parameter estimation with differential privacy*, Annals of Statistics 49 (2021), 2825–2850, [DOI:10.1214/21-AOS2058](https://doi.org/10.1214/21-AOS2058) ([arXiv:1902.04495v5](https://arxiv.org/abs/1902.04495v5)), Section 3.1 (Theorem 3.1) and Section 3.2 (Algorithm 1 and Theorem 3.2).
