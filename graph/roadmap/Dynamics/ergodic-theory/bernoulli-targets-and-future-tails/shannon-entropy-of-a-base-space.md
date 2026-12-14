# Shannon entropy of a base space

Let $(L,\lambda)$ be a standard probability space. Its Shannon entropy $\mathrm H(L,\lambda)$ is

$$
\mathrm H(L,\lambda)=\sum_{\ell\in L}-\lambda(\ell)\log\lambda(\ell)
$$

if $\lambda$ has countable support, and is $\infty$ otherwise. In this formula $\lambda(\ell)$ is the mass of the point $\ell$.

For a probability vector $\bar p=(p_i)_{i\in I}$ on a nonempty finite or countable set $I$, the notation $\mathrm H(\bar p)$ denotes the same Shannon entropy:

$$
\mathrm H(\bar p)=-\sum_{i:\,p_i>0}p_i\log p_i.
$$

The entries satisfy $p_i\geq 0$ and $\sum_{i\in I}p_i=1$. Zero entries are permitted, and the sum may be infinite.

## Depends on

- [Entropy of a finite partition](../kolmogorov-sinai-entropy/partition-entropy.md), for the entropy of a finite vector of atom masses.
- [Shannon entropy](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md), the finite case (in bits there).

## Proof depends on

None; this is a definition.

## Sources

- B. Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, J. Amer. Math. Soc., no. 1, pp. 57–101 (refereed); [arXiv copy 1804.05269v3](https://arxiv.org/pdf/1804.05269v3), Introduction, arXiv PDF p. 1 (Shannon entropy).
