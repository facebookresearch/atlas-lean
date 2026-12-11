# Taylor data for a simple eigenpair

On a complex Hilbert space $H$, let $A(t)$ be a family of compact self-adjoint operators for real $t$ near zero: each operator maps the unit ball into a set with compact closure and satisfies $A(t)^*=A(t)$. Consider an eigenpair branch $A(t)x(t)=\lambda(t)x(t)$ with $x(t)\ne0$, where $\lambda(0)\ne0$ is simple, meaning that its eigenspace is one-dimensional. Its Taylor data at zero consist of the coefficients in the convergent expansions

$$
A(t)=\sum_{k\ge0}t^k A_k,\qquad \lambda(t)=\sum_{k\ge0}t^k\lambda_k,\qquad x(t)=\sum_{k\ge0}t^k x_k.
$$

The convergence for $A$ is in operator norm and for $x$ in Hilbert norm. Each coefficient is the corresponding derivative at zero divided by $k!$; no unit-length normalization is imposed on $x(t)$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/bounded-linear-operator.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/hilbert-adjoint-operator.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 9](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=22), World Scientific, §9.6, p. 236, operator Taylor expansion and simple nonzero eigenpair in (9.27)–(9.30).
