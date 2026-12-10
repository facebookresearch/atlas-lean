# Compactness of sequences of harmonic functions bounded in $L^1$ on compact sets

Let $n \ge 1$, let $\Omega \subseteq \mathbb{R}^n$ be an open set and let $(u_m)_{m \in \mathbb{N}}$ be a sequence of
functions in $C^2(\Omega)$, each harmonic on $\Omega$. Suppose that for every compact set $K \subseteq \Omega$

$$\sup_{m \in \mathbb{N}} \int_K |u_m(x)| \, dx < \infty.$$

Then there are a subsequence $(v_j)_{j \in \mathbb{N}}$ of $(u_m)$ and a function $u$ harmonic on $\Omega$ such
that, for every multi-index $\alpha \in \mathbb{N}_0^n$ (the case $\alpha = 0$ included),
$\partial^\alpha v_j \to \partial^\alpha u$ uniformly on every compact subset of $\Omega$.

## Depends on

- [Harmonic functions on open subsets of $\mathbb{R}^n$](harmonic-function.md)
- [Harmonic functions are smooth](harmonic-functions-are-smooth.md): the partial derivatives of every order exist.

## Proof depends on

- [Interior derivative estimates for harmonic functions](interior-derivative-estimates-for-harmonic-functions.md): with the mean-value property, they bound the derivatives uniformly on compact sets.
- [Mean-value property of harmonic functions, and its converse](../maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md)
- [Continuous functions with the mean-value property are smooth and harmonic](mean-value-property-implies-smooth-and-harmonic.md): the limit is harmonic.

## Sources

- B. K. Driver, *Analysis Tools with Applications*, lecture notes, University of California, San Diego (2003), Corollary 43.18 (compactness of harmonic functions), §43.1, p. 910, [author's copy, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf).
