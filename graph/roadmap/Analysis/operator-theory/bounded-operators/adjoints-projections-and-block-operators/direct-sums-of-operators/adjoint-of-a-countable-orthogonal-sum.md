# The adjoint of a countable orthogonal sum has the adjoint block domain

For $j\ge1$ let $H_j$ be separable complex Hilbert spaces with densely defined linear operators $A_j:D(A_j)\subset H_j\to H_j$. Write $H=\bigoplus_j H_j$ for the families $x=(x_j)$ with $\sum_j\|x_j\|^2<\infty$, with inner product $\langle x,y\rangle=\sum_j\langle x_j,y_j\rangle$, linear in the second variable. Define $Ax=(A_jx_j)_j$ on

$$D(A)=\{x\in H:x_j\in D(A_j)\ \text{for all }j,\quad \sum_j\|A_jx_j\|^2<\infty\}.$$

Then $A$ is densely defined, and

$$D(A^*)=\{y\in H:y_j\in D(A_j^*)\ \text{for all }j,\quad \sum_j\|A_j^*y_j\|^2<\infty\},\qquad (A^*y)_j=A_j^*y_j.$$

No self-adjointness of the blocks is required. The formula checks whether their adjoint images together give a vector of the Hilbert sum, not just whether each image exists.

## Depends on

- [Domain of a countable orthogonal sum of operators](../../../spectral-theory/partial-hilbert-operators/graph-closure-under-orthogonal-decomposition/domain-of-a-countable-orthogonal-sum-of-operators.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): $y\in D(A^*)$ means there is a single $z\in H$ with $\langle Ax,y\rangle=\langle x,z\rangle$ for every $x\in D(A)$; density makes this vector unique.
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): each summand has a countable dense subset, as in the Hilbert-space convention used here.

## Proof depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../../../hilbert-spaces/hilbert-direct-sum-finite.md): finite truncations use the coordinatewise inner-product sum. They approximate each vector in $H$ since its squared norms have summable tails; within a given finite truncation approximate each coordinate by a vector in its dense domain. The resulting finite-support vectors lie in $D(A)$, proving density. If $y\in D(A^*)$, test its identity with $x$ supported only in coordinate $j$, taking arbitrary $x_j\in D(A_j)$. This gives $y_j\in D(A_j^*)$ and $z_j=A_j^*y_j$; since $z\in H$, the necessary summability follows.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): conversely, given the coordinate domain and summability conditions, let $z=(A_j^*y_j)_j\in H$. For $x\in D(A)$, the sums of $\langle A_jx_j,y_j\rangle$ and $\langle x_j,z_j\rangle$ are absolutely convergent by Cauchy–Schwarz for each block and for the two sequences of norms. Summing the coordinate adjoint identities yields the full adjoint identity with this $z$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=102), AMS Graduate Studies in Mathematics 157 (2014), §2.5. The adjoint of the orthogonal sum is posed as an exercise in Problem 2.25, p. 90; (2.98), p. 89, defines the countable sum with square-summable images. The two domain inclusions above verify the exercise for densely defined blocks.
