# Shannon entropy of a base space

Let $(L,\lambda)$ be a standard [probability space](../../../Probability/foundations/probability-measures/is-probability-measure.md). Its Shannon entropy $\mathrm H(L,\lambda)$ is

$$
\mathrm H(L,\lambda)=\sum_{\ell\in L}-\lambda(\{\ell\})\log\lambda(\{\ell\})
$$

if $\lambda$ has countable support, and is $\infty$ otherwise.

For a probability vector $\bar p=(p_i)_{i\in I}$ on a nonempty finite or countable set $I$, with $p_i\geq0$ and $\sum_{i\in I}p_i=1$, its Shannon entropy is

$$
\mathrm H(\bar p)=-\sum_{i:\,p_i>0}p_i\log p_i\in[0,\infty].
$$

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Related results

- [Entropy of a finite partition](../kolmogorov-sinai-entropy/partition-entropy.md)
- [Shannon entropy](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Sources

- B. Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, J. Amer. Math. Soc., no. 1, pp. 57–101; [arXiv copy 1804.05269v3](https://arxiv.org/pdf/1804.05269v3), Introduction, arXiv PDF p. 1.
