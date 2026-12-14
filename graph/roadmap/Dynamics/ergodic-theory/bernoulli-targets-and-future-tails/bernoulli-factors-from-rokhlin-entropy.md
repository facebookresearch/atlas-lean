# Bernoulli factors from Rokhlin entropy

Let $G$ be a countably infinite group and let $G\curvearrowright(X,\mu)$ be a free ergodic probability-measure-preserving action. Freeness means that almost every point has trivial stabilizer. Ergodicity means that every invariant measurable set is null or conull.

Let $(L,\lambda)$ be a probability space, write $h_G(X,\mu)$ for the action's Rokhlin entropy, and let $\mathrm H(L,\lambda)$ be its [base Shannon entropy](shannon-entropy-of-a-base-space.md). If

$$
\mathrm H(L,\lambda)\leq h_G(X,\mu),
$$

then $G\curvearrowright(X,\mu)$ factors onto the [Bernoulli shift](bernoulli-shift-over-a-countable-group.md) $G\curvearrowright(L^G,\lambda^G)$.

That is, there is a measurable map $\phi:X\to L^G$ that pushes $\mu$ to $\lambda^G$ and intertwines the actions. The bound is non-strict and includes equality.

## Expansion

- Record the definition of the Rokhlin entropy $h_G(X,\mu)$ of a probability-measure-preserving action, which the quoted passages name but do not define (Seward, Introduction).
- Decompose the proof of Theorem 1.1 into separately stated, sourced prerequisites.

## Depends on

- [Shannon entropy of a base space](shannon-entropy-of-a-base-space.md)
- [Bernoulli shift over a countable group](bernoulli-shift-over-a-countable-group.md)

## Proof depends on

- Seward, proof of Theorem 1.1.

## Sources

- B. Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, J. Amer. Math. Soc., no. 1, pp. 57–101 (refereed); [arXiv copy 1804.05269v3](https://arxiv.org/pdf/1804.05269v3), Theorem 1.1, arXiv PDF p. 4.
