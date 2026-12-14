# Disjoint planar segments can require binary space partitions of size Ω(n log n / log log n)

For $n \ge 1$, let $b(n)$ be the least $m$ such that every set of $n$ pairwise disjoint line segments in the plane admits a [binary space partition](binary-space-partition-of-disjoint-planar-segments.md) of size at most $m$. Then, for $n \ge 3$, where $n \log n / \log\log n$ is defined and positive, $b(n) = \Omega(n \log n / \log\log n)$ (Tóth): there are sets of $n$ disjoint segments for which every BSP has size $\Omega(n \log n / \log\log n)$.

## Depends on

- [Binary space partition of disjoint planar segments](binary-space-partition-of-disjoint-planar-segments.md)

## Related topics

- [Disjoint planar segments admit a binary space partition of size O(n log n / log log n)](binary-space-partitions-of-size-n-log-n-over-log-log-n.md): the matching upper bound.

## Remarks

The source's claims beyond the statement above. TOPP 14 records that "Tóth improved the trivial $\Omega(n)$ lower bound to $\Omega(n\log n/\log\log n)$" (Partial and Related Results).

## Sources

- Cs. D. Tóth, "A note on binary plane partitions", *Discrete & Computational Geometry* 30 (2003), 3–16, doi:[10.1007/s00454-003-2921-x](https://doi.org/10.1007/s00454-003-2921-x): abstract (p. 3, "We show that the minimal size of a BSP for $n$ disjoint line segments in the plane is $\Omega(n \log n/\log\log n)$ in the worst case"), the definition of $p_2(n)$ as the maximum over sets of $n$ segments of the minimal size of a BSP, and Theorem 1 ($p_2(n) = \Omega(n \cdot \log n/\log\log n)$, p. 4), whose proof in Section 3 bounds the BSPs of its sets $L_k$ of $n_k = 2^{\Theta(k \log k)}$ segments (the size of a BSP as $|L| + |P|$, and Lemma 6, pp. 10–11) and concludes "Lemma 6 immediately implies Theorem 1" (p. 11).
- Cs. D. Tóth, "Binary plane partitions for disjoint line segments", *Discrete & Computational Geometry* 45 (2011), 617–646, doi:[10.1007/s00454-011-9341-0](https://doi.org/10.1007/s00454-011-9341-0); author version at <http://csabatoth.org/bsp16.pdf>: Section 1 ("there are sets of $n$ disjoint line segments for which any BSP has $\Omega(n \log n/ \log \log n)$ size", citing the note above).
- [The Open Problems Project, problem 14](https://topp.openproblem.net/p14), source file `Problems/P.000014` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Partial and Related Results.
