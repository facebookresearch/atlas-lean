# The supersymmetric Dirac block and the domain of its square

Let $A$ be a densely defined closed operator on a separable complex Hilbert space $H$. On the Hilbert orthogonal sum $H\oplus H$ define

$$D(u,v)=(A^*v,Au),\qquad \mathcal D(D)=\mathcal D(A)\oplus\mathcal D(A^*).$$

Then $D$ is self-adjoint. Its square is the direct sum of the two adjoint products, with their actual composition domains:

$$D^2(u,v)=(A^*Au,AA^*v),\qquad \mathcal D(D^2)=\mathcal D(A^*A)\oplus\mathcal D(AA^*).$$

In particular both $A^*A$ and $AA^*$ are self-adjoint. The first input of $D$ is acted on by $A$, not by $A^*$.

## Depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../../../hilbert-spaces/hilbert-direct-sum-finite.md): the norm on this pair is $(\|u\|^2+\|v\|^2)^{1/2}$ and the inner product is the sum of the two component inner products.
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability refers to the Hilbert norm topology.
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): equality with the adjoint requires equality of domains as well as equality of values.

## Proof depends on

- [Closedness of the adjoint, and the closure as the double adjoint](../../../symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md): closedness of $A$ gives density of $\mathcal D(A^*)$ and $A^{**}=A$, so $D$ has dense domain. For $(x,y)$ to belong to $\mathcal D(D^*)$ there must be $(p,q)$ with $\langle A^*v,x\rangle+\langle Au,y\rangle=\langle u,p\rangle+\langle v,q\rangle$ for every domain pair $(u,v)$. Setting $v=0$ forces $y\in\mathcal D(A^*)$ and $p=A^*y$; setting $u=0$ forces $x\in\mathcal D(A^{**})=\mathcal D(A)$ and $q=Ax$. Conversely these conditions give the identity. This proves $D^*=D$. A domain pair belongs to $\mathcal D(D^2)$ precisely when $A^*v\in\mathcal D(A)$ and $Au\in\mathcal D(A^*)$. Applying $D$ again gives the displayed diagonal action.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../../spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): represent the self-adjoint $D$ as multiplication by a real function $m$ on its maximal domain. Its composition square is maximal multiplication by $m^2$: if $m^2f$ and $f$ are square integrable, then so is $mf$, by $|m|^2\le1+|m|^4$. Such real multiplication is self-adjoint: testing the adjoint identity on functions supported on $\{|m|\le n\}$ identifies the adjoint value with $m^2 f$ there; these sets exhaust the space up to null sets. Hence $D^2$ is self-adjoint. Its dense product domain makes each block domain dense, and testing the two summands separately gives the adjoint of the diagonal sum as the sum of the two block adjoints on their product domain. Equality with $D^2$ now identifies each block with its own adjoint.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=227), AMS Graduate Studies in Mathematics 157 (2014), §8.4. Self-adjointness and the square of the block are posed as an exercise in Problem 8.4, printed p. 215. Compare the adjoint and closure in §2.2, Lemma 2.4, pp. 73–74, and the products in §8.4, Theorem 8.6, p. 214.
