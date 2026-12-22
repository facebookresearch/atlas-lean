# Insertion into a packed memory array

Let $A,A'$ be packed memory arrays over the same linearly ordered type, both with $2^h$ segments of $s$ slots, where $h,s$ are natural numbers. Fix real threshold parameters $0<\rho_L<\rho_R<\tau_R<1$ and an element $x$ of the type. The arrays have the layout in [Packed memory arrays](../packed-memory-array.md).

Inserting $x$ into $A$ can yield $A'$ if and only if the stored list of $A'$ is a permutation of $x$ followed by the stored list of $A$, and there is a choice of segment and window satisfying all of the following conditions.

1. Choose a segment with natural index $j<2^h$. All elements of $A$ before the segment are at most $x$, and all those after it are at least $x$.
2. Count $x$ in the segment and in each ancestor for the density tests. If the resulting segment density is at most its [Upper density threshold in a packed memory array](upper-threshold.md), use the segment itself, regardless of the lower bound. Otherwise use the nearest strict ancestor passing the [Density test for a packed memory array window](density-test.md). If none passes, this choice of $j$ gives no result. Densities divide the augmented count by the number of slots, with division by zero giving zero.
3. Use the window of that node as in [Windows in a packed memory array](windows.md). Every slot outside it is unchanged. Write $w$ for its length and $k$ for one plus its original element count. In $A'$, for every pair of natural numbers $a\le b\le w$, the number of occupied slots with offsets in $[a,b)$ from the start of the window differs from $(b-a)k/w$ by strictly less than one.

The array is not resized. With $s=0$ the list condition cannot hold. With $h=0$ there is just the root segment, with upper threshold $\tau_R$ and no strict ancestor.

## Remarks

The source's claims beyond the statement above. For a full segment, Bender, Demaine and Farach-Colton (§2.3, p. 9 of the authors' copy) test and redistribute the ancestor **before** inserting into the segment. They also rebuild the array separately when its population changes by a constant factor.

## Sources

- Michael A. Bender, Erik D. Demaine and Martín Farach-Colton, [*Cache-Oblivious B-Trees*](https://erikdemaine.org/papers/CacheObliviousBTrees_SICOMP/paper.pdf), SIAM Journal on Computing 35(2) (2005), §2.3, pp. 8–9 of the authors' copy, for the tree, thresholds and redistribution. The segment choice, counting $x$ before testing ancestors, and the discrepancy bound specifying even spacing are conventions of this insertion relation.
