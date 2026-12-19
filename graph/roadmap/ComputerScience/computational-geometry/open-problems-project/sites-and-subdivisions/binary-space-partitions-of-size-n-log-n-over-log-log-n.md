# Disjoint planar segments admit a binary space partition of size O(n log n / log log n)

For $n \ge 3$, where $n \log n / \log\log n$ is defined and positive, every set of $n$ pairwise disjoint line segments in the plane admits an auto-partition of size $O(n \log n / \log\log n)$ (Tóth), with a constant independent of the set; in particular, since every auto-partition is a [binary space partition](binary-space-partition-of-disjoint-planar-segments.md), it admits a BSP of this size. The bound concerns the number of fragments only.

## Depends on

- [Binary space partition of disjoint planar segments](binary-space-partition-of-disjoint-planar-segments.md)

## Remarks

The source's claims beyond the statement above. TOPP 14 asks: "Is it possible to construct a binary space partition (BSP) for $n$ disjoint line segments in the plane of size less than $\Theta(n \log n)$?" (Statement), with status "Solved by Csaba Tóth" (Status/Conjectures). Tóth's 2011 paper writes that the bound "is best possible apart from the constant factor" (abstract; see the [lower bound](lower-bound-on-binary-space-partitions-of-segments.md)) and that "The proof is constructive and leads to a deterministic algorithm for constructing a BSP tree in $O(n \,\mathrm{polylog}\, n)$ time" (Section 1). TOPP 14 also records that "The upper bound of $O(n\log n)$ was established by Paterson and Yao" (Partial and Related Results). On height, Tóth writes: "Our algorithm produces, for $n$ segments, a BSP whose height may be as large as $O(n)$ (e.g., if there are $n$ boundary segments, and they are all adjacent to a convex cycle $\varphi$)." (Section 7); see the [question on logarithmic height](optimal-size-binary-space-partitions-of-logarithmic-height.md).

## Sources

- Cs. D. Tóth, "Binary plane partitions for disjoint line segments", *Discrete & Computational Geometry* 45 (2011), 617–646, doi:[10.1007/s00454-011-9341-0](https://doi.org/10.1007/s00454-011-9341-0); author version at <http://csabatoth.org/bsp16.pdf>: Theorem 1 and Theorem 2 (BSPs and auto-partitions of size $O(n \log n/\log\log n)$), and Section 7 (the BSPs constructed may have height linear in $n$).
- [The Open Problems Project, problem 14](https://topp.openproblem.net/p14), source file `Problems/P.000014` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
