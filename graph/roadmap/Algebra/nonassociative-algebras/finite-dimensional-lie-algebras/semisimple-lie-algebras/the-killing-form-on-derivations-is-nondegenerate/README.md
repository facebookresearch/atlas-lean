# The Killing form on derivations is nondegenerate on the inner derivations

Let $L$ be a finite-dimensional Lie algebra over a field $K$, with nondegenerate Killing form. A derivation is a $K$-linear map $D:L\to L$ satisfying $D[x,y]=[Dx,y]+[x,Dy]$. Write $\mathfrak d$ for their Lie algebra under commutator and $U$ for the subspace of inner derivations $\operatorname{ad}(x):y\mapsto[x,y]$. The restriction to $U$ of the Killing form of $\mathfrak d$ is nondegenerate: an element of $U$ orthogonal to all of $U$ is zero. The Killing form of a Lie algebra is the trace form of its adjoint action.

## Idea

The form being restricted lives on the *derivation algebra*. On the inner derivations its values can be computed by the Killing form of their own Lie algebra. The adjoint map identifies this latter algebra with $L$ when the Killing form of $L$ is nondegenerate.

Source: Mathlib, [`LieDerivation.IsKilling.killingForm_restrict_range_ad_nondegenerate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Derivation/Killing.lean#L91 "LieDerivation.IsKilling.killingForm_restrict_range_ad_nondegenerate").

## Statements

- [The Killing form on derivations is nondegenerate on the inner derivations](statement.md)

## In Mathlib

- [`LieDerivation.IsKilling.exists_eq_ad`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Derivation/Killing.lean#L108 "LieDerivation.IsKilling.exists_eq_ad") — innerness of derivations under the same hypotheses.
