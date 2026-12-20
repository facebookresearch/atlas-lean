# An inverse-moment test for atoms created by a rank-one perturbation

Let $\mu$ be a probability measure on $\mathbb R$, $H=L^2(\mu;\mathbb C)$, and $\alpha\in\mathbb R\setminus\{0\}$. On the maximal domain of multiplication by $t$ set

$$
(A_\alpha f)(t)=t f(t)+\alpha\int f\,d\mu.
$$

For $E\in\mathbb R$ put $J_E=\int |t-E|^{-2}\,d\mu(t)$, assigning infinity at $t=E$. Then $E$ is an eigenvalue of $A_\alpha$ if and only if

$$
J_E<\infty\qquad\text{and}\qquad 1+\alpha\int (t-E)^{-1}\,d\mu(t)=0.
$$

The second integral is ordinary and absolutely convergent under the first condition. When both conditions hold the eigenspace is one-dimensional and the spectral measure of the constant vector $1$ for $A_\alpha$ has mass $1/(\alpha^2J_E)$ at $E$. No gap around $E$ in the support of $\mu$ is needed.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the Hilbert space $H=L^2(\mu;\mathbb C)$.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): multiplication by $t$ on its maximal domain $\{f:tf\in L^2(\mu)\}$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the projection-valued measure of the self-adjoint operator $A_\alpha$.
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md)
- [Spectral integration against a projection-valued measure](../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the spectral measure $\mu_y$ of a vector $y$, here $y=1$.

## Proof depends on

- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)

## Expansion

A good expansion links:

- A page stating that multiplication by a real measurable function on its maximal domain is self-adjoint.
- A page stating that a bounded symmetric perturbation of a self-adjoint operator, on the same domain, is self-adjoint.
- A page stating that the spectral projection of a singleton $\{E\}$ of a self-adjoint operator is the orthogonal projection onto $\ker(A-E)$ (Teschl, §4.1, (4.3)–(4.5), p. 132, for singleton spectral projections).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), AMS Graduate Studies in Mathematics 157 (2014), §6.1, Problem 6.4, printed p. 160, for the rank-one update.

The main result is derived here.
