# Eigenvalue counts in isolated Gerschgorin discs

If, for a set $I$ of indices, the union of the Gerschgorin discs of a complex square matrix with indices in $I$ is disjoint from the discs with the other indices, it contains exactly $|I|$ eigenvalues, counted with algebraic multiplicity. Indices are counted, not distinct discs: discs that coincide count separately, so for $\operatorname{diag}(0,0,3)$ the first two indices give the single disc $\{0\}$, which contains the two eigenvalues equal to $0$. The classical proof follows the matrices $A(t)$ that join the diagonal part of $A$ at $t=0$ to $A$ at $t=1$: their discs stay inside the discs of $A$, the eigenvalues move continuously as a multiset, so the number of them in the isolated union cannot change, and at $t=0$ the eigenvalues are the diagonal entries.

- [An isolated union of Gerschgorin discs holds as many eigenvalues as discs](eigenvalues-in-an-isolated-union-of-gerschgorin-discs.md)
- [The diagonal-to-matrix homotopy keeps its eigenvalue count in an isolated union of discs](homotopy-keeps-its-eigenvalue-count-in-an-isolated-union.md)
- [Gerschgorin discs along the diagonal-to-matrix homotopy](gerschgorin-discs-along-the-diagonal-homotopy.md)
- [Matched lists keep their count in each of two separated sets](matched-lists-keep-their-count-in-separated-sets.md)

## Related topics

- [Gerschgorin's circle theorem](../gerschgorin-circle-theorem.md)
- [Eigenvalue multisets depend continuously on the matrix](../eigenvalue-multisets-depend-continuously-on-the-matrix.md)
