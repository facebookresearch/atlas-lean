# When a product of two elements is squarefree

Let $M$ be a commutative monoid with zero in which nonzero factors can be cancelled. Assume that a divisor $a$ of any product $bc$ can be written $a=a_1a_2$ with $a_1\mid b$ and $a_2\mid c$.

For $x,y\in M$, the product $xy$ is squarefree if and only if $x$ and $y$ are each squarefree and every common divisor of $x$ and $y$ is a unit. An element is squarefree when no square of a nonunit divides it. The common-divisor condition uses multiplication alone; it is not a Bézout identity.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [squarefree_mul_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Squarefree/Basic.lean#L228 "squarefree_mul_iff").
