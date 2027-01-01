# The squared Hilbert–Schmidt sum of a Hankel matrix is the sum of its squared symbol weighted by the anti-diagonal lengths

Use indices $i,j,n=0,1,2,\ldots$. Let $(k_n)$ be a sequence of complex numbers and let $K_{ij}=k_{i+j}$ be its Hankel matrix.

**Lemma.** In $[0,\infty]$,

$$
\sum_{(i,j)\in\mathbb N\times\mathbb N}|k_{i+j}|^2=\sum_{n\ge0}(n+1)\,|k_n|^2 .
$$

In particular the Hankel matrix $(k_{i+j})$ is a [Hilbert–Schmidt matrix](../../compact-and-fredholm/hilbert-schmidt-operators/is-hilbert-schmidt.md) exactly when $\sum_{n\ge0}(n+1)|k_n|^2<\infty$, and then its [squared Hilbert–Schmidt norm](../../compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq.md) is $\sum_{n\ge0}(n+1)|k_n|^2$.

## Depends on

- [Hilbert–Schmidt matrix](../../compact-and-fredholm/hilbert-schmidt-operators/is-hilbert-schmidt.md)
- [Squared Hilbert–Schmidt norm of a matrix](../../compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq.md)

## Proof depends on

- [Number of Einstein-solid microstates](../../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/card-antidiagonal-tuple.md), with $N=2$, for the $n+1$ pairs $(i,j)$ with $i+j=n$.
- [The supremum of initial partial sums](../../../../Topology/infinite-sums/extended-nonnegative-series-as-suprema-of-partia/the-supremum-of-initial-partial-sums.md), for both sides as suprema of their sums over the finite triangles $i+j\le N$ and the partial sums up to $N$.
- The finite triangles $\{(i,j):i+j\le N\}$ exhaust $\mathbb N\times\mathbb N$ through an increasing sequence of finite sets, along which the sum of a nonnegative family in $[0,\infty]$ is a supremum (plain text).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
