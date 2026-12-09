# Privacy–accuracy–sample-size minimax trade-offs for linear regression and logistic models

Under central $(\varepsilon, \delta)$-DP ($0 < \varepsilon < 1$, $\delta < n^{-(1+\omega)}$ for fixed $\omega > 0$), $d$-dimensional Gaussian linear regression has risk $\Omega(\sigma^2(d/n + d^2/(n^2 \varepsilon^2)))$ (matched up to logs by noisy gradient descent under (D1), (D2), (P1) and item 1's $n$-condition); local $\varepsilon$-DP logistic regression has risk $\Theta(\min(d, d^2/(n \varepsilon^2)))$.

Let $d \ge 1$, $n \ge 1$, and consider i.i.d. observations $D = \{(y_i, \mathbf{x}_i)\}_{i=1}^n$.

1. **Central $(\varepsilon, \delta)$-DP Gaussian linear regression (Cai, Wang, and Zhang 2021, Theorems 4.1–4.2).** Consider $y_i = \mathbf{x}_i^\top \beta + \xi_i$ with $\xi_i \sim \mathcal{N}(0, \sigma^2)$ independent of $\mathbf{x}_i$ and design covariance $\Sigma_x = \mathbb{E}[\mathbf{x} \mathbf{x}^\top]$. Let $\mathcal{M}_{\varepsilon, \delta}$ denote the class of $(\varepsilon, \delta)$-differentially private estimators, adjacent data sets being those that differ by one individual datum.
   - **Lower bound (Theorem 4.1):** Over the class $\mathcal{P}(\sigma, d, \Theta)$ of these models with $\Theta = \{\beta \in \mathbb{R}^d : \|\beta\|_2 \le 1\}$, if $0 < \varepsilon < 1$ and $\delta < n^{-(1+\omega)}$ for some fixed $\omega > 0$, then

$$
\inf_{M \in \mathcal{M}_{\varepsilon, \delta}} \sup_{P \in \mathcal{P}(\sigma, d, \Theta)} \mathbb{E}_P\bigl[\|M(y, X) - \beta\|_{\Sigma_x}^2\bigr] \gtrsim \sigma^2 \left(\frac{d}{n} + \frac{d^2}{n^2 \varepsilon^2}\right).
$$

   - **Upper bound (Theorem 4.2, Algorithm 4):** Under assumptions (D1) ($\|\mathbf{x}\|_2 < c_x$ almost surely), (D2) ($\mathbb{E}\mathbf{x} = 0$ and $1/L < d\, \lambda_{\min}(\Sigma_x) \le d\, \lambda_{\max}(\Sigma_x) < L$), and (P1) ($\|\beta\|_2 < c_0$), full-batch noisy projected gradient descent (Algorithm 4) with step size $\eta^0 = d / (2L)$, truncation level $R = \sigma\sqrt{2 \log n}$, noise scale $B = 4(R + c_0 c_x) c_x$, feasibility radius $C = c_0$, initial value $\beta^0 = 0$, $T = 8 L^2 \log(c_0^2 n)$ iterations, and $n \ge K R d^{3/2} \sqrt{\log(1/\delta)} \log n \log\log n / \varepsilon$ is $(\varepsilon, \delta)$-DP and achieves, with probability at least $1 - c_1 e^{-c_2 n} - c_1 e^{-c_2 d} - c_1 e^{-c_2 \log n}$,

$$
\|\beta^T - \beta\|_{\Sigma_x}^2 \lesssim \sigma^2 \left(\frac{d}{n} + \frac{d^2 \log(1/\delta) \log^3 n}{n^2 \varepsilon^2}\right).
$$

2. **Local $\varepsilon$-DP logistic regression minimax rate (Duchi, Jordan, and Wainwright 2018, Section 5.2.1, Corollary 6).** Under sequentially interactive $\varepsilon$-LDP for the logistic family $\mathcal{P}$ of distributions on $(X, Y) \in \{-1, 1\}^d \times \{-1, 1\}$ with $P(Y = y \mid X = x) = (1 + e^{-y \theta^\top x})^{-1}$ and $\|\theta\|_2^2 \le d$, the minimax squared $\ell_2$ risk obeys, for every $\varepsilon > 0$,

$$
\mathfrak{M}_n\bigl(\theta(\mathcal{P}),\, \|\cdot\|_2^2 \wedge d;\, \varepsilon\bigr) \ge \min\!\left(\frac{d}{4},\; \frac{d^2}{4 n (e^{\varepsilon} - 1)^2}\right).
$$

For $\varepsilon \in (0, 1]$, this scales as $\Omega(\min(d, d^2 / (n \varepsilon^2)))$ and is matched asymptotically by sequentially interactive locally private stochastic gradient descent with Polyak–Ruppert averaging and unbiased $\ell_2$-ball gradient privatization.

## Depends on

- [Locally differentially private Assouad minimax lower bound](private-assouad-minimax-lower-bound.md)
- [Central differential privacy minimax risk for low-dimensional mean estimation](central-dp-score-attack-and-minimax-mean-bounds.md)
- [Population least-squares characterization](../../../linear-models-multivariate/ordinary-least-squares/is-min-on-population-least-squares-iff.md)
- [Private stochastic convex optimization has the non-private rate in the common regime](../../../../ComputerScience/cryptography/privacy-accounting-lower-bounds-and-private-learning/private-convex-optimization-and-noisy-sgd/dp-sco-optimal-rate.md)

## Proof depends on

- [Locally differentially private Assouad minimax lower bound](private-assouad-minimax-lower-bound.md)
- [Central differential privacy minimax risk for low-dimensional mean estimation](central-dp-score-attack-and-minimax-mean-bounds.md)
- [Private stochastic convex optimization has the non-private rate in the common regime](../../../../ComputerScience/cryptography/privacy-accounting-lower-bounds-and-private-learning/private-convex-optimization-and-noisy-sgd/dp-sco-optimal-rate.md)

## Expansion

A good expansion states the four intermediate results as their credited sources state them, with locators:

1. **Regression score-attack lower bound (Cai, Wang, and Zhang 2021, Section 4.1, Lemma 4.1 and Theorem 4.1):** the tracing-score properties and minimax lower bound under $0 < \varepsilon < 1$ and $\delta < n^{-(1+\omega)}$.
2. **Noisy gradient descent upper bound (Section 4.2, Algorithm 4, Lemma 4.2, and Theorem 4.2):** the $(\varepsilon, \delta)$-DP calibration and high-probability convergence bound under (D1), (D2), and (P1).
3. **Locally private logistic regression lower bound (Duchi, Jordan, and Wainwright 2018, Section 5.2.1, Corollary 6):** the hypercube application of Proposition 3 to the logistic family on $\{-1, 1\}^d \times \{-1, 1\}$.
4. **Locally private SGD attainment (Section 5.2.1, Lemma 2):** unbiased $\ell_2$-ball privatization of individual gradients combined with Polyak–Juditsky averaged SGD.

## Sources

- T. T. Cai, Y. Wang, and L. Zhang, *The cost of privacy: Optimal rates of convergence for parameter estimation with differential privacy*, Annals of Statistics 49 (2021), 2825–2850, [DOI:10.1214/21-AOS2058](https://doi.org/10.1214/21-AOS2058) ([arXiv:1902.04495v5](https://arxiv.org/abs/1902.04495v5)), Section 4.1 (Lemma 4.1, Theorem 4.1) and Section 4.2 (Algorithm 4, Lemma 4.2, Theorem 4.2).
- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax optimal procedures for locally private estimation*, Journal of the American Statistical Association 113 (2018), 182–201, [DOI:10.1080/01621459.2017.1389735](https://doi.org/10.1080/01621459.2017.1389735), Section 5.2.1, Lemma 2 and Corollary 6.
