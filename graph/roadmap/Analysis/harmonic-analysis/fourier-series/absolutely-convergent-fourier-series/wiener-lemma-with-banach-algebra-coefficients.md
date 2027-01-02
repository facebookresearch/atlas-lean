# Wiener's lemma for Fourier series with coefficients in a Banach algebra

Let $\mathcal A$ be a complex Banach algebra with unit $1$, not necessarily commutative, let $n \ge 1$, and let $(a_k)_{k \in \mathbb Z^n}$ be a family in $\mathcal A$ with $\sum_{k \in \mathbb Z^n} \|a_k\| < \infty$. For $t \in \mathbb R^n / \mathbb Z^n$ put

$$
F(t) = \sum_{k \in \mathbb Z^n} a_k\, e^{2\pi i \langle k, t \rangle} \in \mathcal A .
$$

If $F(t)$ is invertible in $\mathcal A$ for every $t \in \mathbb R^n / \mathbb Z^n$, then there is a family $(b_k)_{k \in \mathbb Z^n}$ in $\mathcal A$ with $\sum_{k \in \mathbb Z^n} \|b_k\| < \infty$ and

$$
F(t)^{-1} = \sum_{k \in \mathbb Z^n} b_k\, e^{2\pi i \langle k, t \rangle} \qquad \text{for every } t \in \mathbb R^n / \mathbb Z^n .
$$

For $\mathcal A = \mathbb C$ and $n = 1$ this is [Wiener's 1/f theorem](wiener-inverse-closed.md) with period $1$.

## Depends on

- [Wiener algebra on the circle](in-wiener-algebra.md): the scalar class of absolutely convergent series that the hypothesis generalizes.

## Proof depends on

- [The Banach algebra of absolutely convergent Fourier series with coefficients in a Banach algebra](banach-algebra-of-absolutely-convergent-vector-fourier-series.md)
- [Patching local inverses of an absolutely convergent Fourier series](patching-local-inverses-in-the-vector-wiener-algebra.md)
- [Fourier transform on the Schwartz space](../../fourier-transform/fourier-transform-clm.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../../distributions/test-function-partition-of-unity.md)
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md)

## Expansion

A good expansion first compares the statement with the theorem of Bochner and Phillips, then gives pages for:

- the Banach algebra of all series $\sum_k a_k e^{2\pi i \langle k, t \rangle}$ with $\sum_k \|a_k\| < \infty$, normed by $\sum_k \|a_k\|$, in which the scalar smooth functions on the torus are central, which has [a page](banach-algebra-of-absolutely-convergent-vector-fourier-series.md);
- the localization of a series at a point: after multiplication by a smooth cutoff that shrinks to the point, its difference from its value there has arbitrarily small norm in that algebra;
- the patching of finitely many local inverses by a smooth partition of unity on the torus, which has [a page](patching-local-inverses-in-the-vector-wiener-algebra.md).

What is left is the localization; with it, the local inverses for the patching are $F(t_0)+\psi(F-F(t_0))$ with a cutoff $\psi$ that equals $1$ near $t_0$, inverted by a Neumann series.

## Sources

- S. Bochner and R. S. Phillips, *Absolutely convergent Fourier expansions for non-commutative normed rings*, Ann. of Math. (2) 43 (1942), 409–418 (not read; unverified), for the setting of absolutely convergent Fourier series with coefficients in a noncommutative Banach algebra.

The main result is derived here.
