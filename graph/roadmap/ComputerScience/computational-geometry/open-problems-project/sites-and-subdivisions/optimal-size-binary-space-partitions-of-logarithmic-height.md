# Binary space partitions of disjoint planar segments with optimal size and logarithmic height

For $n \ge 3$, where $n \log n / \log\log n$ is defined and positive, does every set of $n$ pairwise disjoint line segments in the plane admit a [binary space partition](binary-space-partition-of-disjoint-planar-segments.md) whose size is $O(n \log n / \log\log n)$ and whose height is $O(\log n)$, with constants independent of the set? The size bound alone is achieved ([Tóth's theorem](binary-space-partitions-of-size-n-log-n-over-log-log-n.md)) and is optimal ([lower bound](lower-bound-on-binary-space-partitions-of-segments.md)); the question asks for both bounds in one partition.

## Depends on

- [Binary space partition of disjoint planar segments](binary-space-partition-of-disjoint-planar-segments.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. TOPP 14 writes: "As his algorithm produces BSP trees whose height might be linear in $n$, it remains open whether his complexity bound can be achieved while achieving $O(\log n)$ height." (Partial and Related Results). Tóth writes: "It remains an open problem whether a BSP (or an auto-partition) BSP [sic] of size $O(n \log n/ \log \log n)$ and height $O(\log n)$ exists for every set of $n$ disjoint line segments in the plane." (Section 7).

## Sources

- [The Open Problems Project, problem 14](https://topp.openproblem.net/p14), source file `Problems/P.000014` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Partial and Related Results.
- Cs. D. Tóth, "Binary plane partitions for disjoint line segments", *Discrete & Computational Geometry* 45 (2011), 617–646, doi:[10.1007/s00454-011-9341-0](https://doi.org/10.1007/s00454-011-9341-0); author version at <http://csabatoth.org/bsp16.pdf>: Section 7.
