# Chaining mutual information generalization bound

Combining Dudley chaining with mutual information, the expected generalization gap is bounded by a chained sum of square roots of mutual informations between the sample and successively finer quantizations of the output.

Let $S = (Z_1, \dots, Z_n)$ be i.i.d. with law $\mu$, $W = \mathcal{A}(S)$ the output of a (randomized) learning algorithm in a measurable space $\mathcal{W}$ with a metric $d$, and $\operatorname{gen}(w, S) = \mathbb{E}_{Z \sim \mu}\ell(w, Z) - \frac1n\sum_i\ell(w, Z_i)$. Assume the process $\{\operatorname{gen}(w, S)\}_{w \in \mathcal{W}}$ is separable and has sub-Gaussian increments: $\operatorname{gen}(w, S) - \operatorname{gen}(w', S)$ is $\frac{d(w,w')}{\sqrt n}$-sub-Gaussian for all $w, w'$. Let $(\mathcal{P}_k)_{k \ge k_0}$ be a nested sequence of finite measurable partitions of $\mathcal{W}$ with $\mathcal{P}_{k_0} = \{\mathcal{W}\}$, every cell of $\mathcal{P}_k$ of $d$-diameter at most $2^{-k}$, and measurable quantization maps $[\cdot]_k$ sending $w$ to a fixed representative of its cell, such that $\operatorname{gen}([W]_k, S) \to \operatorname{gen}(W, S)$ in $L^1$ as $k \to \infty$.

**Theorem (Asadi-Abbe-Verdu).** Then

$$
\big|\mathbb{E}\operatorname{gen}(W, S)\big| \le \frac{3\sqrt2}{\sqrt n}\sum_{k = k_0 + 1}^{\infty}2^{-k}\sqrt{I(S; [W]_k)} ,
$$

with $I$ the mutual information. The bound is an alternative to Dudley's entropy-integral bound (with $I(S; [W]_k) \le \log|\mathcal{P}_k|$) and to the single-scale mutual-information bound of Xu and Raginsky; it is not claimed to improve both for every choice of partitions.

## Expansion

Telescope $\operatorname{gen}(W, S)$ along the chain of cell representatives, bound each increment's expectation by the decoupling lemma (Donsker-Varadhan) for a sub-Gaussian process with variance proxy set by the cell diameter, and note the data processing inequality makes $I(S; ([W]_{k}, [W]_{k-1})) = I(S; [W]_k)$ for nested partitions. Summing over scales gives the chained bound. A good expansion adds pages for sub-Gaussian processes indexed by hypotheses, nested partitions and the per-scale decoupling step.

## Depends on

- [Xu–Raginsky mutual-information generalization bound](../../pac-bayes-bounds/information-theoretic-generalization/xu-raginsky-mutual-information-generalization-bound.md)
- [Information-theoretic decoupling lemma via Donsker–Varadhan](../../pac-bayes-bounds/information-theoretic-generalization/decoupling-lemma-via-donsker-varadhan.md)

## Proof depends on

- [Information-theoretic decoupling lemma via Donsker–Varadhan](../../pac-bayes-bounds/information-theoretic-generalization/decoupling-lemma-via-donsker-varadhan.md)
- [Dudley's entropy integral bound for empirical Rademacher complexity](../dudley-entropy-integral-for-rademacher-complexity.md)

## Sources

- Amir R. Asadi, Emmanuel Abbe, Sergio Verdu, *Chaining mutual information and tightening generalization bounds*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018) (2018), Theorem 2 (chaining mutual information bound). [https://proceedings.neurips.cc/paper_files/paper/2018/hash/8d7628dd7a710c8638dbd22d4421ee46-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2018/hash/8d7628dd7a710c8638dbd22d4421ee46-Abstract.html)
