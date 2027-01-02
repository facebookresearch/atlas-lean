# Best continuous approximation to an eigenspace projection

Let $A$ be a possibly unbounded self-adjoint operator on a nonzero separable complex Hilbert space. For $a\in\mathbb R$, let $P_a$ be the orthogonal projection onto $\ker(A-aI)$, let $E$ be the projection-valued measure of $A$, and approximate $P_a$ in operator norm by the operators $f(A)=\int_{\mathbb R}f\,dE$, the bounded spectral integrals of the bounded continuous functions $f:\mathbb R\to\mathbb C$. Then

$$
\min_{f\in C_b(\mathbb R;\mathbb C)}\|P_a-f(A)\|=
\begin{cases}
\tfrac12,&a\text{ is an eigenvalue and an accumulation point of }\sigma(A),\\
0,&\text{otherwise}.
\end{cases}
$$

At an isolated eigenvalue a continuous cutoff gives $P_a$ exactly. At a point which is not an eigenvalue, even a point of the continuous spectrum, the zero function is exact. At a nonisolated eigenvalue the constant function $1/2$ is optimal, and every minimizer must take the value $1/2$ at $a$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Proof depends on

- [The spectrum of a self-adjoint operator from its interval projections](../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/the-spectrum-from-projections-of-open-intervals.md)

## Expansion

A good expansion links:

- A page stating that the spectral projection $E(\{a\})$ of a self-adjoint operator is the orthogonal projection onto $\ker(A-aI)$ (posed as an exercise in Teschl, Problem 3.10, printed p. 111).
- A page for the norm bounds of the bounded Borel functional calculus: $\|g(A)\|\le\sup_{\sigma(A)}|g|$, and $\|g(A)\|\ge c$ whenever $|g|\ge c$ on a Borel set $B$ with $E(B)\ne0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=122), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.7 and Corollary 3.8, (3.55)–(3.56), printed p. 110, for the spectral measure of a self-adjoint operator and the description of its spectrum by spectral projections.

The main result is derived here.
