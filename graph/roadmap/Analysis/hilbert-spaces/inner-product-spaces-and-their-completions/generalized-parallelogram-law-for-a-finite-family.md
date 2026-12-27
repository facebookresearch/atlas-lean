# Generalized parallelogram law for a finite family

Let $x_1,\ldots,x_n$ be vectors in a real or complex Hilbert space, where $n\ge1$. Their pairwise squared distances satisfy

$$\sum_{1\le j<k\le n}\|x_j-x_k\|^2+\left\|\sum_{j=1}^n x_j\right\|^2=n\sum_{j=1}^n\|x_j\|^2.$$

Every unordered pair is counted once, and the vectors need not be orthogonal. In particular, with $m=n^{-1}\sum_j x_j$, the sum of pairwise squared distances is $n\sum_j\|x_j-m\|^2$. It vanishes precisely when all the vectors coincide. For two vectors the displayed formula is the usual parallelogram identity.

## Depends on

- [Hilbert space](hilbert-space.md): the norm comes from the inner product: $\|x\|^2=\operatorname{Re}\langle x,x\rangle$.

## Proof depends on

- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md)

## Expansion

A good expansion links:

- a page for the squared norm of a finite sum: $\|\sum_j y_j\|^2=\sum_j\|y_j\|^2+2\sum_{j<k}\operatorname{Re}\langle y_j,y_k\rangle$ in a real or complex inner product space;
- a page for the squared norm of a difference: $\|x-y\|^2=\|x\|^2+\|y\|^2-2\operatorname{Re}\langle x,y\rangle$;
- a page for the parallelogram identity for two vectors (Teschl, §0.3, (0.47), printed p. 23);
- [Hilbert space](hilbert-space.md) and [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md), for the norm given by the inner product and its definiteness.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=37), AMS Graduate Studies in Mathematics 157 (2014), §0.3, for the setting: Problem 0.19, printed p. 25, poses the finite-family identity in a complex Hilbert space as an exercise and names (0.47), printed p. 23, as its two-vector case. The main result is derived here.
