# Patching local inverses of an absolutely convergent Fourier series

Let $\mathcal A$, $n$ and $W(\mathcal A)$ be as for the [Banach algebra of absolutely convergent Fourier series with coefficients in $\mathcal A$](banach-algebra-of-absolutely-convergent-vector-fourier-series.md), and let $a\in W(\mathcal A)$. Suppose that every point $t_0\in\mathbb T^n$ has an open neighbourhood $U$ and an element $g_U\in W(\mathcal A)$ that is invertible in $W(\mathcal A)$ and satisfies $F_{g_U}=F_a$ on $U$. Then $a$ is invertible in $W(\mathcal A)$, and $F_{a^{-1}}(t)=F_a(t)^{-1}$ for every $t$.

## Depends on

- [The Banach algebra of absolutely convergent Fourier series with coefficients in a Banach algebra](banach-algebra-of-absolutely-convergent-vector-fourier-series.md)

## Proof depends on

- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../../distributions/test-function-partition-of-unity.md)
- The union of a locally finite family of closed sets is closed (`LocallyFinite.isClosed_iUnion` in Mathlib), for the supports of the periodized functions

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
