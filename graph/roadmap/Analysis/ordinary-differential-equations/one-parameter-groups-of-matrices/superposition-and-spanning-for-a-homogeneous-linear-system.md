# Superposition and spanning for a homogeneous linear system

Let $I$ be a real interval with nonempty interior. Let $P$ be a constant real $n\times n$ matrix or a continuous real $n\times n$ matrix function on $I$. The superposition assertion here is restricted to a family of size $n$, the dimension of the system. Suppose $x_1,\ldots,x_n:I\to\mathbb R^n$ solve $x'=P(t)x$ on $I$, with the derivative taken from within $I$ at any included endpoint.

For any real constants $c_1,\ldots,c_n$, the function

$$x(t)=\sum_{j=1}^n c_j x_j(t)$$

is a solution on $I$. If the $x_j$ are linearly independent as functions over $\mathbb R$, every solution on $I$ has this form. Independence here means that a constant linear combination vanishing on all of $I$ has every coefficient zero.

## Depends on

- [Homogeneous first-order system with constant matrix coefficients](homogeneous-system-with-a-constant-coefficient-matrix.md): in the time-dependent case the matrix in the same equation varies continuously with time.
- [Matrix Operator](../linear-systems-and-fundamental-matrices/matrix-operator.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): continuity of the entries on the interval.
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Derivative within a set under a fixed scalar action](../../calculus-in-normed-spaces/frechet-derivatives/derivative-within-a-set-under-a-fixed-scalar-action.md): constant coefficients, also at endpoints in the interval.
- [Derivative within a set of a finite sum](../../calculus-in-normed-spaces/frechet-derivatives/derivative-within-a-set-of-a-finite-sum.md): sum the derivatives within the interval.
- [Uniqueness from an interior time on a closed interval](../existence-and-uniqueness-of-solutions/picard-iteration/uniqueness-from-an-interior-time-on-a-closed-interval.md): take $S_t=\mathbb R^n$ on a compact subinterval containing the initial time in its interior.
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): bound the operator norm of $P$ on each compact subinterval for uniqueness.
- [A linearly independent family of as many vectors as the dimension spans the space](../../../LinearAlgebra/bases-and-dimension/span-eq-top-of-card-eq-finrank.md): applied to the values at one interior time.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.12 (11 December 2026), §3.3, p. 136 (componentwise differentiation and the system), Theorem 3.3.1 and (3.2), p. 137 (both assertions and independence as functions), in the real case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`HasDerivWithinAt.const_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Mul.lean#L185) and [`HasDerivWithinAt.fun_sum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Add.lean#L210) (differentiation within the interval), [`ODE_solution_unique_of_mem_Icc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean#L252) (agreement on a compact subinterval from equality at an interior time and a uniform Lipschitz bound in the state).
