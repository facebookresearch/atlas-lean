# The homotopy category of an n-fold Segal space

Let $X$ be an $n$-fold Segal space, $n\geq 1$. Use homotopy pullbacks in the Segal condition in each direction, without requiring Reedy fibrancy. Fixing all indices up to and including a zero index, the diagram in the subsequent directions is essentially constant: the degeneracies from the all-zero value in those directions give a weak equivalence from a constant diagram. The objects of the ordinary category $h_1(X)$ are the vertices of $X_{0,\ldots,0}$. For objects $x,y$, form the hom object

$$
H_X(x,y)=\lbrace x\rbrace\times^h_{X_{0,\bullet}} X_{1,\bullet}
                 \times^h_{X_{0,\bullet}}\lbrace y\rbrace ,
$$

using source and target in the first direction. The bullet stands for the remaining $n-1$ indices, and the endpoints are constant in those indices.

For $n=1$, the arrows from $x$ to $y$ in $h_1(X)$ are the connected components $\pi_0 H_X(x,y)$. To compose classes through a common endpoint, use the Segal comparison from $X_2$ to $X_1\times^h_{X_0}X_1$ with the two outer endpoints fixed. Invert the induced bijection on components, then restrict to the edge from vertex $0$ to vertex $2$.

For $n>1$, the arrows from $x$ to $y$ are the **isomorphism classes of objects** of $h_1(H_X(x,y))$. Composition uses the Segal condition in the first direction.

## Depends on

- [Category](../../../../categories-and-functors/category.md)
- [Simplicial set](../../../../../Topology/simplicial-homotopy-theory/simplicial-set.md)
- [Diagram model structures and realization](../../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md)
- [Segal and complete Segal-space presentations](../../../../../Topology/simplicial-homotopy-theory/development-route/complete-segal-presentations.md)
- [Complete multi-fold Segal model structures](../../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [The hom object as an endpoint fibre](../hom-objects-and-parallel-cells/endpoint-hom-fibre.md)

## References

- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf), *Algebraic & Geometric Topology* 19 (2019), 533–655. Published version: Definition 1.4 and Remarks 1.5–1.6 (pp. 539–540), §§1.3.1–1.3.2, especially Definition 1.9 (pp. 540–541), Definitions 2.2–2.4 (p. 552), Definition 2.11 (pp. 556–557) and Definition 2.17 (p. 560).
