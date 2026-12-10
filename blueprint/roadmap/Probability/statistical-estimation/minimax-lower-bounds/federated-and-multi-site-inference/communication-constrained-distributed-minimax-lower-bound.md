# Information-theoretic minimax lower bounds for communication-constrained distributed estimation

When $m$ distributed machines each observe $n$ i.i.d. samples from a $d$-dimensional normal location model $\mathcal{N}(\theta, \sigma^2 I_d)$ ($\theta \in [-1, 1]^d$) and communicate independently with budgets $B_1, \dots, B_m$ bits, the minimax squared $\ell_2$ risk scales at least as $\Omega((\sigma^2 d / (m n)) \cdot \min(m n / \sigma^2, m / \log m, m / (\sum_{i=1}^m \min(1, B_i/d)\log m)))$.

Let $m \ge 2$, $n \ge 1$, $d \ge 1$, $\sigma > 0$, and let machine $i \in \{1, \dots, m\}$ hold a communication budget of $B_i \ge 1$ bits under an **independent (one-round) protocol**, in which each machine maps its local sample to a $B_i$-bit message $Y_i$ independently of other machines and a fusion center outputs an estimator $\hat{\theta}(Y_{1:m})$.

1. **$d$-dimensional Gaussian mean estimation (Zhang, Duchi, Jordan, and Wainwright 2013, Section 3.3, Theorem 2).** Let $\mathcal{N}_d = \{\mathcal{N}(\theta, \sigma^2 I_d) : \theta \in [-1, 1]^d\}$, where each of the $m$ machines receives an i.i.d. sample of size $n$. There exists a universal constant $c > 0$ such that the independent-protocol minimax squared $\ell_2$ risk satisfies

$$
M_{\mathrm{ind}}(\theta, \mathcal{N}_d, B_{1:m}) \ge c\, \frac{\sigma^2 d}{m n} \min\!\left\{\frac{m n}{\sigma^2},\; \frac{m}{\log m},\; \frac{m}{\sum_{i=1}^m \min\{1, B_i / d\}\, \log m}\right\}.
$$

2. **Bounded-support single-sample estimation (Proposition 2).** Let $\mathcal{P}_d$ be the class of distributions supported on $[-1, 1]^d$, and assume each of the $m$ machines receives a single sample ($n = 1$). There exists a universal constant $c > 0$ such that

$$
M_{\mathrm{ind}}(\theta, \mathcal{P}_d, B_{1:m}) \ge c\, \frac{d}{m} \min\!\left\{m,\; \frac{m}{\sum_{i=1}^m \min\{1, B_i / d\}}\right\}.
$$

## Depends on

- [Fano minimax lower bound for estimation over a separated packing](../fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)
- [Tensorization of KL divergence and product Pinsker bounds](../../../../InformationTheory/information-inequalities/kl-tensorization-and-product-conditioning/kl-tensorization-for-products.md)

## Proof depends on

- [Fano minimax lower bound for estimation over a separated packing](../fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)
- [Tensorization of KL divergence and product Pinsker bounds](../../../../InformationTheory/information-inequalities/kl-tensorization-and-product-conditioning/kl-tensorization-for-products.md)

## Sources

- Y. Zhang, J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Information-theoretic lower bounds for distributed statistical estimation with communication constraints*, Advances in Neural Information Processing Systems 26 (NeurIPS 2013), [NeurIPS PDF](https://proceedings.neurips.cc/paper_files/paper/2013/file/d6ef5f7fa914c19931a55bb262ec879c-Paper.pdf), Section 3.3, Theorem 2 (Eq. 9) and Proposition 2 (Eq. 10).
