# Continuation of a hyperbolic periodic orbit

Let $f(x,\lambda)$ be jointly $C^k$ on $U\times\Lambda$, where $U\subseteq\mathbb R^n$ is open and $\Lambda\subseteq\mathbb R^m$ is an open neighborhood of zero, defining an autonomous vector field at each parameter, $k\ge1$, with a nonconstant periodic orbit through $x_0$ at $\lambda=0$. Suppose that orbit is hyperbolic: none of the eigenvalues of its transverse return derivative has modulus $1$.

Fix a local transverse section through $x_0$. For parameters sufficiently near zero there is a $C^k$ choice $x_0(\lambda)$ on that section, with $x_0(0)=x_0$, through which the field $f(\cdot,\lambda)$ has a periodic orbit. This assertion does not hold the period fixed.

## Depends on

- [Fixed-time and section-return linearizations](fixed-time-and-section-return-linearizations.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): apply it on the section to $P_\Sigma(y,\lambda)-y$; the derivative in $y$ is $A-I$, invertible because $1$ is not a transverse eigenvalue.
- [Smooth dependence on initial data](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md): apply smooth dependence to the augmented field $(f(x,\lambda),0)$ before solving the hit equation for time.

## Expansion

Attach the parameter-dependent return construction in the proof of Lemma 12.7, p. 319: the same section stays transverse, and its return map is jointly $C^k$ in the section point and parameter near the reference return.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=330), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §12.2, Lemma 12.7 and its proof, p. 319, with the local return defined in (12.9), p. 317.
