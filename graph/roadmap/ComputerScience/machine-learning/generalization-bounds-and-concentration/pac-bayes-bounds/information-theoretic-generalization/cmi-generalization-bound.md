# Steinke–Zakynthinou CMI generalization bound

For any $[0, 1]$-valued loss and any learning algorithm $\mathcal{A}$, the expected generalization error is bounded by $\sqrt{\frac{2}{n} \mathrm{CMI}_\mu(\mathcal{A})}$, bridging VC dimension, compression, stability, and differential privacy.

Let $n \ge 1$, let $\mu$ be a data distribution on $\mathcal{Z}$, let $\ell : \mathcal{W} \times \mathcal{Z} \to [0, 1]$ be a measurable bounded loss function, and let $\mathcal{A}$ be a learning algorithm with conditional mutual information $\mathrm{CMI}_\mu(\mathcal{A})$ (measured in nats).

Then the expected generalization error of $\mathcal{A}$ satisfies

$$
\bigl|\operatorname{gen}(\mu, \mathcal{A})\bigr| = \bigl|\mathbb{E}[L_\mu(\mathcal{A}(S)) - L_S(\mathcal{A}(S))]\bigr| \le \sqrt{\frac{2}{n} \, \mathrm{CMI}_\mu(\mathcal{A})}.
$$

For a general $[a, b]$-bounded loss ($a \le b$), the right-hand side scales linearly by $(b - a)$. The proof rewrites the expected generalization error via the supersample as

$$
\operatorname{gen}(\mu, \mathcal{A}) = \mathbb{E}_{\tilde{Z}, U, W}\left[ \frac{1}{n} \sum_{i=1}^{n} \bigl(\ell(W, \tilde{Z}_{i, 1 - U_i}) - \ell(W, \tilde{Z}_{i, U_i})\bigr) \right],
$$

observes that conditioned on $\tilde{Z}$ and fixed $w$ each summand is symmetric in $[-1, 1]$ and hence $1$-sub-Gaussian (so their average is $n^{-1/2}$-sub-Gaussian), applies the Donsker–Varadhan decoupling lemma conditionally on $\tilde{Z}$, and finishes by Jensen's inequality on the square root.

## Depends on

- [Conditional information from marginal kernels](../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/conditional-information-from-marginal-kernels.md)
- [Expected generalization error of a randomized learning algorithm](expected-generalization-error-of-randomized-algorithm.md)
- [Conditional mutual information (CMI) of a learning algorithm](conditional-mutual-information-of-algorithm.md)

## Proof depends on

- [Conditional information from marginal kernels](../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/conditional-information-from-marginal-kernels.md)
- [Expected generalization error of a randomized learning algorithm](expected-generalization-error-of-randomized-algorithm.md)
- [Conditional mutual information (CMI) of a learning algorithm](conditional-mutual-information-of-algorithm.md)
- [Information-theoretic decoupling lemma via Donsker–Varadhan](decoupling-lemma-via-donsker-varadhan.md)

## Sources

- T. Steinke and L. Zakynthinou, *Reasoning about generalization via conditional mutual information*, Proceedings of the 33rd Conference on Learning Theory (COLT 2020), PMLR 125, 3437–3456, Theorem 1.2(1) and Corollary 5.2 (from Theorem 5.1). <https://proceedings.mlr.press/v125/steinke20a.html>
