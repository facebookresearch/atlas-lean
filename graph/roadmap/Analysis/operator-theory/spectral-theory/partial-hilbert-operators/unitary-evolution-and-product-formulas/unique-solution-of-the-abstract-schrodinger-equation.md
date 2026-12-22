# Uniqueness for the abstract Schrödinger initial value problem

Let $A$ be a self-adjoint operator on a separable complex Hilbert space $H$, and fix $x\in D(A)$. Among functions $u:\mathbb R\to H$ taking values in $D(A)$ and differentiable in the norm of $H$ at every real time, exactly one satisfies

$$
u(0)=x,\qquad i u'(t)=A u(t)\quad(t\in\mathbb R).
$$

It is $u(t)=e^{-itA}x$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md)

## Expansion

Attach the derivative bound for the increment of a Hilbert-space-valued curve from Teschl, §5.1, Problem 5.2, p. 148, used for a curve with zero derivative.

- Prove that if $\psi : \mathbb R \to H$ is differentiable in norm, then for $s \le t$, $\|\psi(t) - \psi(s)\| \le M|t - s|$ with $M = \sup_{\tau \in [s, t]} \|\psi'(\tau)\|$ (stated without proof in Teschl, 2014, §5.1, Problem 5.2, p. 148).
## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §5.1, (5.4)–(5.5) and Lemma 5.2, p. 146; §1.2, p. 48 (separability convention).
