# Bernoulli partitions with prescribed distribution

Let $G$ be a countably infinite group and let $G\curvearrowright(X,\mu)$ be an aperiodic ergodic probability-measure-preserving action. Aperiodicity means that almost every orbit is infinite, and ergodicity means that every invariant measurable set is null or conull.

Let $\Sigma$ be a $G$-invariant sub-$\sigma$-algebra and let $\bar p$ be a probability vector. Write $\mathrm H(\bar p)$ for its [Shannon entropy](shannon-entropy-of-a-base-space.md) and $h_G(X,\mu\mid\Sigma)$ for the action's Rokhlin entropy relative to $\Sigma$.

If

$$
\mathrm H(\bar p)\leq h_G(X,\mu\mid\Sigma),
$$

then there is a partition $\alpha$ with $\operatorname{dist}(\alpha)=\bar p$ which is $G$-Bernoulli over $\Sigma$, in Seward's terminology in §3. Here $\operatorname{dist}(\alpha)$ denotes the vector of the $\mu$-measures of its atoms.

The distribution is exactly $\bar p$, and the inequality includes equality.

## Expansion

- Record the definitions this statement uses that the quoted passages do not give: the Rokhlin entropy of an action relative to a $G$-invariant sub-$\sigma$-algebra, $h_G(X,\mu\mid\Sigma)$, and a partition that is $G$-Bernoulli over a $G$-invariant sub-$\sigma$-algebra (Seward, §3).
- Decompose the proof of Theorem 9.1 into separately stated, sourced prerequisites.

## Depends on

- [Shannon entropy of a base space](shannon-entropy-of-a-base-space.md)
- [Entropy of a finite partition](../kolmogorov-sinai-entropy/partition-entropy.md), for finite vectors of atom masses.
- [Measurable partition modulo null sets](../kolmogorov-sinai-entropy/is-measurable-partition.md), for finite observations modulo null sets.

## Proof depends on

- Seward, §9, proof of Theorem 9.1.

## Sources

- B. Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, J. Amer. Math. Soc., no. 1, pp. 57–101 (refereed); [arXiv copy 1804.05269v3](https://arxiv.org/pdf/1804.05269v3), §9, Theorem 9.1, arXiv PDF p. 31 (partition existence with the prescribed distribution).
