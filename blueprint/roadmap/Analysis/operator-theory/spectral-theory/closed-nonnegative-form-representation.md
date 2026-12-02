# Representation of a densely defined closed nonnegative form

Let $H$ be a complex Hilbert space and let $D\subseteq H$ be a dense linear subspace. Let $q:D\times D\to\mathbb C$ be a Hermitian sesquilinear form, conjugate-linear in the first argument, with $q(x,x)\ge0$. Assume the form is closed: $D$ is complete for

$$\|x\|_q^2=\|x\|_H^2+q(x,x).$$

Then there is a unique nonnegative self-adjoint operator $A$ on $H$ such that

$$D=D(A^{1/2}),\qquad q(x,y)=\langle A^{1/2}x,A^{1/2}y\rangle_H\quad(x,y\in D).$$

The operator and the form need not be bounded. The density and closedness hypotheses are retained.

## Depends on

- [Densely defined operators and adjoints](densely-defined-hilbert-operators-and-adjoints.md)
- [Unbounded spectral resolution and calculus](unbounded-spectral-resolution-and-calculus.md)

## Proof depends on

- [Hilbert-space Riesz representation](../../hilbert-spaces/riesz-representation-hilbert.md)
- [Positive bounded operators](../bounded-operators/positive-operator-hilbert.md)
- [Spectral integration](spectral-integration-against-a-pvm.md)

## Sources

- Michael Reed and Barry Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised and enlarged edition, Academic Press, 1980.
- John B. Conway, *A Course in Functional Analysis*, second edition, Springer, 1990.
