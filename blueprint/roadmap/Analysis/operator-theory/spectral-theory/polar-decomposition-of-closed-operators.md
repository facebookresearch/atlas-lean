# Polar decomposition of a closed densely defined operator

Let $T:H\to K$ be a closed densely defined linear operator between complex Hilbert spaces. Then $T^*T$ is nonnegative and self-adjoint. Put $|T|=(T^*T)^{1/2}$. One has

$$D(|T|)=D(T),\qquad \|\,|T|x\|=\|Tx\|\quad(x\in D(T)).$$

There is a unique bounded partial isometry $U:H\to K$ with initial space $(\ker T)^\perp$, final space $\overline{\operatorname{ran}T}$, and $T=U|T|$ on this common domain. Here $U$ is an isometry on its initial space and zero on its orthogonal complement. The range of $T$ need not be closed, and neither $T$ nor $H$ is assumed nonzero.

## Depends on

- [Closedness of a partial linear map](partial-hilbert-operators/closed-partial-linear-map.md)
- [The adjoint of a partial linear map](partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)
- [The nonnegative self-adjoint square root](unbounded-spectral-theory/nonnegative-self-adjoint-square-root.md)
- [Self-adjointness of the closed-operator adjoint square](unbounded-spectral-theory/closed-operator-adjoint-square.md)

## Proof depends on

- [Closed nonnegative form representation](closed-nonnegative-form-representation.md)
- [Finite Hilbert products](../../hilbert-spaces/hilbert-direct-sum-finite.md)

## Proof outline

Use the closed form $x\mapsto\|Tx\|^2$. For two Hilbert spaces, pass to the block operator $(x,y)\mapsto(0,Tx)$ on $H\oplus K$; the finite-product construction makes this a one-space application without changing $D(T)$.

## Sources

- Michael Reed and Barry Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised and enlarged edition, Academic Press, 1980.
- John B. Conway, *A Course in Functional Analysis*, second edition, Springer, 1990.
- Tarcsay and Sebestyén, *Complex Analysis and Operator Theory* 19 (2025), article 178, Corollary 2.7, with G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Graduate Studies in Mathematics 99, AMS, 2009, Problem 3.11 (the two-space polar identities).
