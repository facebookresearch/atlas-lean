# Endpoint law for weighted walks with a free end

Let $G$ be a nonnegative real matrix on a nonempty finite set $S$. Suppose $G^k$ is entrywise positive for some integer $k\ge1$. For its spectral radius $\lambda$, let $v$ be a positive left eigenvector, written $v^{\mathsf T}G=\lambda v^{\mathsf T}$. Fix $a\in S$. Write $W_n(a,b)=(G^n)_{ab}$ for the total weight of length-$n$ walks from $a$ to $b$, multiplying the entries of $G$ along each walk.

For all sufficiently large $n$ the weights $W_n(a,b)$ are positive for all $b\in S$. The endpoint of a walk from $a$ sampled in proportion to its weight, with the endpoint unrestricted, satisfies

$$\lim_{n\to\infty}\frac{W_n(a,b)}{\sum_{d\in S}W_n(a,d)}=\frac{v_b}{\sum_{d\in S}v_d}.$$

For each $b,c\in S$ one also has

$$\lim_{n\to\infty}\frac{W_n(a,b)}{W_n(a,c)}=\frac{v_b}{v_c}.$$

## Depends on

- [Walk length generating functions](walk-length-resolvent.md)

## Proof depends on

- [Coefficients of walk generating functions for a primitive matrix](primitive-walk-coefficients.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), Cambridge University Press, first edition (2009). Equation (79), p. 337 (walk weights); Definitions V.5–V.6 and Note V.31(ii), pp. 341–342 (positive power); Theorem V.7, proof (vi), p. 345 (eventual nonvanishing); Lemma V.1, p. 346, and (93), p. 347; (97) and the probability immediately following it, p. 348 (the two limits).
