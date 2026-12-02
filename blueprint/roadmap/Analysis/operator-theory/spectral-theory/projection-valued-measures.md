# Projection-valued measures on a Hilbert space

Let $(X,\Sigma)$ be a measurable space and let $H$ be a complex Hilbert space. A projection-valued measure on $(X,\Sigma)$ is a map $P:\Sigma\to B(H)$ such that each $P(E)$ is an orthogonal projection, $P(\varnothing)=0$, $P(X)=I$, and $P(E\cap F)=P(E)P(F)$. For every pairwise disjoint sequence $(E_n)$ in $\Sigma$ and every $x\in H$,

$$P\!\left(\bigcup_nE_n\right)x=\sum_nP(E_n)x$$

with convergence in the Hilbert norm. Thus the countable additivity is in the strong operator topology.

For $x,y\in H$, the associated finite scalar measure is $\mu_{x,y}(E)=\langle x,P(E)y\rangle$, with inner product linear in the second argument. In particular $\mu_x=\mu_{x,x}$ is positive and $\mu_x(X)=\|x\|^2$. The space $H$ may be nonseparable or zero.

## Depends on

- [Bounded Hilbert adjoints](../bounded-operators/hilbert-adjoint-operator.md)
- [Positive bounded operators](../bounded-operators/positive-operator-hilbert.md)

## Sources

- Michael Reed and Barry Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised and enlarged edition, Academic Press, 1980.
- John B. Conway, *A Course in Functional Analysis*, second edition, Springer, 1990.
- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Graduate Studies in Mathematics 99, AMS, 2009, §§2.2 and 3.1, Theorem 3.1 (projection-valued spectral measures).
- C. Remling, *Functional Analysis* lecture notes, Chapter 10, Definition 10.1: resolutions of the identity on an arbitrary σ-algebra and Hilbert space.
