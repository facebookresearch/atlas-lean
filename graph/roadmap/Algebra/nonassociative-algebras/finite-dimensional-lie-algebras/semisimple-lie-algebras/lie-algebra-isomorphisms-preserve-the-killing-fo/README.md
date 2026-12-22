# Lie algebra isomorphisms preserve the Killing form

Let $L,L'$ be Lie algebras over a commutative ring $R$, and let $e:L\to L'$ be an $R$-linear isomorphism preserving Lie brackets. Write $\kappa_L(x,y)$ for the trace of $\operatorname{ad}(x)\circ\operatorname{ad}(y)$ on $L$, where $\operatorname{ad}(x)z=[x,z]$, and define $\kappa_{L'}$ in the same way. For all $x,y\in L$, $\kappa_{L'}(e(x),e(y))=\kappa_L(x,y)$. Here the module trace is computed in a finite basis when one exists and is zero otherwise.

## Idea

The isomorphism transports $\operatorname{ad}(x)$ by conjugation: acting on $e(z)$ is the same as acting on $z$ and then applying $e$. Thus the two composites used for the Killing forms describe one operator in different coordinates. Taking a trace removes the coordinate change.

Source: Mathlib, [`LieAlgebra.killingForm_of_equiv_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Killing.lean#L113 "LieAlgebra.killingForm_of_equiv_apply").

## Statements

- [Lie algebra isomorphisms preserve the Killing form](statement.md)
- [Nondegeneracy of the Killing form of a Lie algebra](nondegeneracy-of-the-killing-form-of-a-lie-algeb.md) — This defines the nondegeneracy property to which preservation of the form applies.
