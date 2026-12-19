# Taylor data for a simple eigenpair

Let $H$ be a complex Hilbert space. For real $t$ near $0$, let $A(t):H\to H$ be bounded and complex-linear, compact (the image of the unit ball has compact closure), and self-adjoint. Assume $A$ is real analytic at $0$ in the operator norm. Fix an eigenpair branch $A(t)x(t)=\lambda(t)x(t)$ with $x(t)\ne0$, and assume $\lambda(t)$ and $x(t)$ are real analytic at $0$, the latter in the Hilbert norm. Suppose $\lambda_0=\lambda(0)\ne0$ and $\ker(A(0)-\lambda_0 I)=\mathbb C x(0)$. The Taylor data are the coefficients of the convergent expansions

$$
A(t)=\sum_{k\ge0}t^k A_k,\qquad \lambda(t)=\sum_{k\ge0}t^k\lambda_k,\qquad x(t)=\sum_{k\ge0}t^k x_k.
$$

The convergence for $A$ is in operator norm and for $x$ in Hilbert norm. Each coefficient is the corresponding derivative at zero divided by $k!$; no unit-length normalization is imposed on $x(t)$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 9](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=22), World Scientific, §9.6, p. 236, operator Taylor expansion and simple nonzero eigenpair in (9.27)–(9.30).
