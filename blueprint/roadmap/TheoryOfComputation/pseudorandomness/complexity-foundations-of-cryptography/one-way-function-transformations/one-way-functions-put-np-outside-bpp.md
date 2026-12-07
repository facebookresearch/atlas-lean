# One-way functions put NP outside BPP

If a one-way function exists, then $\mathsf{NP} \not\subseteq \mathsf{BPP}$.

## Proof sketch

Consider the NP language of pairs $(y, w)$ such that some preimage of $y$ extends the prefix $w$. A bounded-error polynomial-time decider for it, amplified to error $2^{-2n}$, recovers a preimage bit by bit by self-reducibility, inverting $f$ with probability close to one on every image.

## Depends on

- [One-way function families](../../../structural-complexity/time-and-space-classes/time-and-space-complexity-classes/part-03/is-one-way-function.md)
- [The complexity class NP](../../../structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/np.md)
- [BPP](../../../structural-complexity/time-and-space-classes/time-and-space-complexity-classes/part-01/bpp.md)

## Proof depends on

- [Error reduction for BPP](../../../randomized-counting-and-interactive-complexity/probabilistic-complexity-classes/bounded-error-probabilistic-classes-rp-and-bpp/error-reduction-for-bpp.md)
- [One-way functions imply P ≠ NP](owf-implies-p-ne-np.md)

## Sources

- O. Goldreich, "Foundations of Cryptography, Volume 1: Basic Tools", Cambridge University Press, 2001.
- S. Arora and B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009.
