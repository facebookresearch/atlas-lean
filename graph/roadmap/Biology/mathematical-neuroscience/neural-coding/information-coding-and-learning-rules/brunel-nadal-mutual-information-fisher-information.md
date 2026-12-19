# Brunel-Nadal asymptotic link between mutual information and Fisher information

For a large population of conditionally independent neurons encoding a scalar stimulus, the Shannon mutual information between stimulus and responses is determined by the Fisher information: it equals the stimulus entropy minus half the average log of $2\pi e$ over the Fisher information.

Let $\theta \in \Theta \subseteq \mathbb{R}$ have a prior density $p$ with finite differential entropy $H(\theta)$, and let the responses $r = (r_1, \dots, r_N)$ be conditionally independent given $\theta$ with densities $f_i(r_i \mid \theta)$ that are twice continuously differentiable in $\theta$ and satisfy the usual regularity conditions for asymptotic normality of the posterior, with population Fisher information $J_N(\theta) = \sum_{i=1}^N J_i(\theta) > 0$ growing linearly in $N$.

**Theorem (Brunel and Nadal, 1998).** Under the hypotheses above, as $N \to \infty$

$$
I(\theta; r) = H(\theta) - \int_{\Theta} p(\theta)\, \frac{1}{2} \log\Big(\frac{2\pi e}{J_N(\theta)}\Big)\, d\theta + o(1) ,
$$

so in the large-population limit maximizing the Fisher information (for example by choosing tuning curves) maximizes the Shannon information, and both criteria select the same efficient codes.

## Depends on

None.

## Proof depends on

- [Fisher information](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)
- [Cramér–Rao inequality](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)
- [Differential entropy and Gaussian maximum entropy](../../../../InformationTheory/channel-coding/differential-entropy-and-gaussian-maximum-entropy.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Asymptotic normality of the posterior for large conditionally independent populations.
2. Conditional entropy of the stimulus given the responses and its Fisher-information expansion.
3. The mutual-information formula and its consequences for optimal tuning.

## Sources

- [N. Brunel and J.-P. Nadal, *Mutual information, Fisher information, and population coding*, Neural Comput. 10 (1998), 1731-1757](https://doi.org/10.1162/089976698300017115)
