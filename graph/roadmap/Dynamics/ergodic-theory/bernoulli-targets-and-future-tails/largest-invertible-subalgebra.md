# The largest subalgebra with invertible pullback

Let $T:X\to X$ preserve a probability $\mu$ on $(X,\mathcal B)$ and be measurable. Write $\mathfrak B$ for the event algebra modulo null sets, $U[B]=[T^{-1}B]$ for pullback and $\mathfrak D_T$ for the future tail.

The map $U$ is injective, and $\mathfrak D_T$ is a sub-σ-algebra with $U\mathfrak D_T=\mathfrak D_T$. It is the largest sub-σ-algebra on which $U$ acts bijectively: every sub-σ-algebra $\mathfrak A\subseteq\mathfrak B$ with $U\mathfrak A=\mathfrak A$ lies in $\mathfrak D_T$. In particular, for an automorphism modulo null sets, $U\mathfrak B=\mathfrak B$ and $\mathfrak D_T=\mathfrak B$.

## Expansion

- Injectivity of pullback on event classes.
- Invariance of the future tail under pullback: $U\mathfrak D_T=\mathfrak D_T$.
- Maximality among sub-σ-algebras that $U$ maps onto themselves.
- Equality of the tail and the whole algebra for automorphisms modulo null sets.

## Depends on

- [The future tail](invertible-observations-and-the-future-tail.md)

## Proof depends on

- [Distance by symmetric difference](../../../MeasureTheory/measures/measures-and-countable-additivity/symmetric-difference-distance-on-measurable-sets/extended-distance-measured-by-disagreement.md)
- [Measure preservation](../ergodic-theorems-and-averages/measure-preserving-transformations/transporting-a-measure-exactly.md)

## Sources

The maximality of the future tail is derived here. The proof is in the commit message.
