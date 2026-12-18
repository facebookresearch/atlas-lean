# Stanhope-Rubin-Swigon theorem: identifiability of linear systems from one trajectory is equivalent to the trajectory not lying in a proper invariant subspace

The coefficient matrix of a linear system is determined by a single trajectory exactly when the initial state lies in no proper invariant subspace, equivalently when its Krylov vectors span the whole space.

Let $A\in\mathbb R^{n\times n}$ and $x(t)=e^{tA}x_0$ for $t\in[0,\infty)$. Say that $A$ is identifiable from the trajectory of $x_0$ if every $B\in\mathbb R^{n\times n}$ with $e^{tB}x_0=e^{tA}x_0$ for all $t\ge0$ equals $A$.

**Theorem (Stanhope, Rubin and Swigon, 2014).** Under the hypotheses above, $A$ is identifiable from the trajectory of $x_0$ if and only if $x_0$ is not contained in any proper $A$-invariant subspace, equivalently:

$$
\operatorname{span}\{x_0,Ax_0,\dots,A^{n-1}x_0\}=\mathbb R^{n}.
$$

The condition holds for almost every $x_0$ when $A$ has a cyclic vector and fails for every $x_0$ otherwise. The source extends the criterion to linear-in-parameter nonlinear systems through the span of the trajectory of the associated regressor, and to discrete samples.

## Depends on

None.

## Proof depends on

- [Krylov subspace](../../../../LinearAlgebra/matrix-decompositions/conjugate-gradient-method/krylov.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Identifiability of a coefficient matrix from one trajectory.
2. Krylov subspaces, cyclic vectors and $A$-invariant subspaces.
3. Proof: the trajectory spans the Krylov subspace, on which $A$ is determined; outside it $B$ may differ.
4. Extensions to linear-in-parameter systems and sampled data.

## Sources

- [S. Stanhope, J. E. Rubin and D. Swigon, *Identifiability of linear and linear-in-parameters dynamical systems from a single trajectory*, SIAM Journal on Applied Dynamical Systems 13(4) (2014), 1792-1815.](https://doi.org/10.1137/130937913)
