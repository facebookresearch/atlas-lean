# Self-adjointness from maximality of the operator square

Let $A$ be a densely defined symmetric operator on a separable complex Hilbert space $H$. Form its square on the composition domain

$$D(A^2)=\{u\in D(A):Au\in D(A)\}.$$

Suppose $D(A^2)$ is dense and $A^2$ has no proper symmetric extension in $H$: every symmetric operator agreeing with $A^2$ throughout $D(A^2)$ has exactly that domain. Then $A$ is self-adjoint on $D(A)$.

The maximality hypothesis is on the **square**. In the observable argument the square is itself the operator representing the squared observable, with the stated composition domain.

## Depends on

- [Symmetric operator](symmetric-operator.md): symmetry is the inner-product identity on the given dense domain.
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): use the composition domain for the square and equality of domains and actions with the adjoint for the conclusion.
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability refers to the ambient Hilbert space.

## Proof depends on

- [Closedness of the adjoint, and the closure as the double adjoint](adjoint-is-closed-and-closure-is-double-adjoint.md): write $B=\overline A$: symmetry implies $A\subseteq A^*$, hence $D(A^*)$ is dense and $B^*=A^*$. For $u\in D(A^2)$ this gives $B^*Bu=A^2u$.
- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](graph-norm-and-smallest-closed-extension.md): $D(B)$ is a Hilbert space with inner product $\langle v,w\rangle+\langle Bv,Bw\rangle$. The operator $B^*B$ is symmetric because its pairing on its domain is $\langle Bv,Bw\rangle$.
- [Riesz representation theorem for Hilbert spaces](../../hilbert-spaces/riesz-representation-hilbert.md): for any $h\in H$, Riesz representation in that graph inner product gives $w\in D(B)$ such that $\langle Bv,Bw\rangle=\langle v,h-w\rangle$ for all $v\in D(B)$. Thus $Bw\in D(B^*)$ and $(B^*B+I)w=h$. Maximality now gives $A^2=B^*B$, so $A^2+I$ is onto.
- [Kernel of the adjoint of a densely defined operator](kernel-of-the-adjoint.md): on $D(A^2)$ both $(A-iI)(A+iI)$ and $(A+iI)(A-iI)$ equal $A^2+I$, hence both shifts of $A$ are onto. For $y\in D(A^*)$ solve $(A-iI)x=(A^*-iI)y$. Then $y-x\in\ker(A^*-iI)=\operatorname{ran}(A+iI)^\perp=\{0\}$, so $y\in D(A)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=91), AMS Graduate Studies in Mathematics 157 (2014), §2.3, argument at (2.60) immediately before Corollary 2.12, p. 79, using the nonnegative extension in Lemma 2.11, p. 78, and the surjectivity criterion of Lemma 2.3, pp. 71–72. See §2.1, Axioms 2–3, p. 65, for powers of observables, and §2.2, p. 67, for maximality among symmetric extensions.
