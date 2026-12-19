# Overlay of two conforming bisection refinements

The overlay of two conforming bisection refinements of the same initial triangulation is again conforming, and it has at most as many elements as the two refinements together, less those of the initial triangulation.

In the setting of [conforming bisection refinements of $\mathcal{T}_0$](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md), let $\mathcal{T}_1, \mathcal{T}_2 \in \mathbb{T}$. Then their overlay $\mathcal{T}_1 \oplus \mathcal{T}_2$ belongs to $\mathbb{T}$, that is, it is a conforming triangulation of $\Omega$; it is the smallest element of $\mathbb{T}$ that refines both $\mathcal{T}_1$ and $\mathcal{T}_2$; and

$$
\#(\mathcal{T}_1 \oplus \mathcal{T}_2) \le \#\mathcal{T}_1 + \#\mathcal{T}_2 - \#\mathcal{T}_0 .
$$

For $\mathcal{T}_2 = \mathcal{T}_0$ the overlay is $\mathcal{T}_1$ and the bound holds with equality.

## Depends on

- [Conforming bisection refinements and the adaptive finite element loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md)

## Proof depends on

- [Conforming bisection refinements and the adaptive finite element loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md)

## Sources

- [J. M. Cascon, C. Kreuzer, R. H. Nochetto, and K. G. Siebert, Quasi-optimal convergence rate for an adaptive finite element method, *SIAM J. Numer. Anal.* 46 (2008), 2524–2550](https://doi.org/10.1137/07069047X), §2.2, inequality (2.2), and §3.3, Lemma 3.7 with its proof; the source takes the counting argument from Stevenson (2007).
- R. Stevenson, Optimality of a standard adaptive finite element method, *Found. Comput. Math.* 7 (2007), 245–269, <https://doi.org/10.1007/s10208-005-0183-0> (not read; unverified).
