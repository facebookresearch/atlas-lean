# Exponential decay bound for a Hurwitz matrix exponential

Let $A \in \mathbb C^{n \times n}$ ($n \ge 1$) have [eigenvalues](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) $\alpha_1, \dots, \alpha_m$ satisfying $\operatorname{Re} \alpha_j < 0$ for every $j$, and let $\|\cdot\|$ be the induced Euclidean [operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) on $\mathbb C^{n \times n}$. Then for every $\alpha < \min_{1 \le j \le m} (-\operatorname{Re} \alpha_j)$, there exists a constant $C = C(\alpha) > 0$ such that the [matrix exponential](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md) satisfies

$$\|\exp(t A)\| \le C e^{-\alpha t} \qquad \text{for every } t \ge 0.$$

## Depends on

- [Exponential of a complex square matrix](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Laplace transform of the matrix exponential and of the state of a linear system](../../control-theory/realization-theory/laplace-transform-of-the-state-of-a-linear-system.md): the exponential bound in the operator norm of the supremum norm, at every real rate above the real parts of all eigenvalues.
- [Linear maps on finite-dimensional spaces are continuous](../../../Topology/topological-modules/linear-maps-on-finite-dimensional-spaces-are-continuous.md): the comparison of the two operator norms on $\mathbb C^{n \times n}$.
- [A map between seminormed spaces is linear and continuous if and only if it is linear and bounded](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-iff-continuous.md): the constant in that comparison.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, author's preliminary online version of the American Mathematical Society edition (Graduate Studies in Mathematics 140, 2012), <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf> (PDF of 4 December 2013, SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e): §3.2, Corollary 3.6 and its proof, Equation (3.44), p. 71.
