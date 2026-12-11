# The Cayley correspondence on the range of a shifted symmetric operator

Let $H$ be a separable complex Hilbert space. Densely defined symmetric linear operators $A$ on $H$ correspond bijectively to linear isometries $V:D(V)\to H$, with $D(V)$ a linear subspace of $H$, for which $\operatorname{Ran}(I-V)$ is dense in $H$. The correspondence is

$$V((A+iI)x)=(A-iI)x\quad(x\in D(A)),\qquad D(V)=\operatorname{Ran}(A+iI).$$

In particular $\operatorname{Ran}V=\operatorname{Ran}(A-iI)$. In the opposite direction $D(A)=\operatorname{Ran}(I-V)$ and $A((I-V)y)=i(I+V)y$ for $y\in D(V)$. The isometry need not be defined on all of $H$ or extended by zero.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): the density condition means $\overline{\operatorname{Ran}(I-V)}=H$.

## Proof depends on

- [Vectors with the same inner product against every vector are equal](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/inner-product-nondegenerate.md): symmetry gives $\|(A\pm iI)x\|^2=\|Ax\|^2+\|x\|^2$. Thus the forward rule is well defined and isometric; subtracting its two sides from the corresponding inputs gives $(I-V)(A+iI)x=2ix$. Conversely, if $Vy=y$, preservation of the inner product implies $y\perp\operatorname{Ran}(I-V)$. Density and nondegeneracy force $y=0$, so $I-V$ is injective on its domain. Expanding inner products for the inverse rule gives symmetry; forming $A+iI$ and $A-iI$ recovers $V$.

## Related topics

- [Cayley transform of an operator](../../cayley-transform/cayley-transform.md): the bounded-operator definition uses an inverse in the operator algebra, whereas this correspondence only inverts the shift on its range.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=103), second edition, AMS Graduate Studies in Mathematics 157, §2.6, (2.105), Theorem 2.26 and its proof, pp. 91–92; Hilbert-space convention in §2.2, p. 66. Pinned Mathlib, [linear isometries preserve the inner product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/LinearMap.lean#L111-L115 "LinearIsometry.inner_map_map").
