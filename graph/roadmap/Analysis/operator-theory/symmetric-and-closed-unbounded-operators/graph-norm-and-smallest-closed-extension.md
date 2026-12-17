# Graph-norm criterion for closedness, and the closure as the smallest closed extension

Let $A$ be a linear operator on a subspace of a separable complex Hilbert space $\mathcal H$. The graph norm on $\Gamma(A)$ is the norm induced from $\mathcal H\oplus\mathcal H$:

$$\|(\psi,A\psi)\|_{\Gamma(A)}=\big(\|\psi\|^2+\|A\psi\|^2\big)^{1/2}.$$

For operators $A$ and $B$, write $A\subseteq B$ when $D(A)\subseteq D(B)$ and $B\varphi=A\varphi$ for every $\varphi\in D(A)$.

1. $A$ is closed if and only if $\Gamma(A)$ with the graph norm is complete, that is, a Hilbert space.
2. If $A$ is closable, its closure $\overline A$ is the smallest closed extension of $A$: $\overline A$ is closed, $A\subseteq\overline A$, and every closed operator $B$ in $\mathcal H$ with $A\subseteq B$ satisfies $\overline A\subseteq B$.

## Depends on

- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): graphs and closed operators.
- [Inner product on a finite ℓ² product of inner product spaces](../../hilbert-spaces/orthonormal-bases/hilbert-direct-sum-finite.md)
- [Closable operator and its closure](closable-operator-and-closure.md)

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed. (AMS, 2014), [§2.2, paragraph defining operator extensions, p. 67](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=79), and [graph-norm criterion and minimality of the graph closure, p. 72](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=84).
