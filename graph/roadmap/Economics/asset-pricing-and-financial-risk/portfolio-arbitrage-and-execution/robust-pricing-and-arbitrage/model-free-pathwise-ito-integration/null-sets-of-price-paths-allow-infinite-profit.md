# Null sets of price paths allow infinite profit with bounded risk

For the [superhedging outer measure on price paths](superhedging-outer-measure-on-price-paths.md), a set $A \subseteq \Omega$ is a null set if and only if there is a sequence $(H^n) \subseteq \mathcal H_1$ with $\liminf_n (1 + (H^n \cdot S)_T(\omega)) = \infty$ for every $\omega \in A$.

## Depends on

- [Superhedging outer measure on price paths](superhedging-outer-measure-on-price-paths.md)

## Proof

If such a sequence exists, then for each $\varepsilon \in (0, 1]$ the strategies $\varepsilon H^n \in \mathcal H_\varepsilon$ satisfy

$$\liminf_n (\varepsilon + (\varepsilon H^n \cdot S)_T) = \varepsilon\liminf_n (1 + (H^n \cdot S)_T) \ge 1_A$$

since this is infinite on $A$ and nonnegative elsewhere. Hence $\bar P(A) \le \varepsilon$ for all $\varepsilon$.

Conversely, if $\bar P(A) = 0$, choose for every $n$ strategies $(H^{n,m})_m \subseteq \mathcal H_{2^{-n-1}}$ with $\liminf_m (2^{-n-1} + (H^{n,m} \cdot S)_T) \ge 1_A$, and set $G^m = \sum_{n=0}^m H^{n,m} \in \mathcal H_1$. As in the proof of countable subadditivity, for every $k$

$$\liminf_m (1 + (G^m \cdot S)_T) \ge \sum_{n=0}^k \liminf_m (2^{-n-1} + (H^{n,m} \cdot S)_T) \ge (k + 1)1_A,$$

so the left side is infinite on $A$.

## Sources

- N. Perkowski and D. J. Prömel, "Pathwise stochastic integrals for model free finance", *Bernoulli* 22(4):2486–2520, 2016, <https://doi.org/10.3150/15-BEJ735>, read from the ISI/BS electronic reprint arXiv:1311.6187v4, which differs from the original only in pagination and typographic detail: Section 2.1, Lemma 2.4 and its proof.
