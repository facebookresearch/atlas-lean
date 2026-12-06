# Representation of a densely defined closed nonnegative form

Let $H$ be a complex Hilbert space and let $D\subseteq H$ be a dense linear subspace. Let $q:D\times D\to\mathbb C$ be a Hermitian sesquilinear form, conjugate-linear in the first argument, with $q(x,x)\ge0$. Assume the form is closed: $D$ is complete for

$$\|x\|_q^2=\|x\|_H^2+q(x,x).$$

Then there is a unique nonnegative self-adjoint operator $A$ on $H$ such that

$$D=D(A^{1/2}),\qquad q(x,y)=\langle A^{1/2}x,A^{1/2}y\rangle_H\quad(x,y\in D).$$

The operator and the form need not be bounded. The density and closedness hypotheses are retained.

## Depends on

- [Closedness of a partial linear map](partial-hilbert-operators/closed-partial-linear-map.md)
- [The adjoint of a partial linear map](partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)
- [The nonnegative self-adjoint square root](unbounded-spectral-theory/nonnegative-self-adjoint-square-root.md)
- [Self-adjointness of real measurable spectral integrals](unbounded-spectral-theory/unbounded-real-borel-calculus.md)

## Proof depends on

- [Hilbert-space Riesz representation](../../hilbert-spaces/riesz-representation-hilbert.md)
- [Positive bounded operators](../bounded-operators/positive-operator-hilbert.md)
- [Spectral integration](spectral-integration-against-a-pvm.md)

## Sources

- Michael Reed and Barry Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised and enlarged edition, Academic Press, 1980.
- John B. Conway, *A Course in Functional Analysis*, second edition, Springer, 1990.
- Tarcsay and Sebestyén, *Complex Analysis and Operator Theory* 19 (2025), article 178, Corollary 2.7 (closed nonnegative forms on an arbitrary Hilbert space).
