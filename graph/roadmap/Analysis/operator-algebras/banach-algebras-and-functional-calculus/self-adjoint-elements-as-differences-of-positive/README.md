# Self-adjoint elements as differences of positive parts

Let $A$ be a possibly nonunital topological star ring with a compatible real module action commuting with multiplication on both sides and a nonunital continuous functional calculus for self-adjoint elements. For each self-adjoint $a∈A$, subtracting its negative part from its positive part gives $a$. Self-adjoint means $a^{\ast}=a$. The positive and negative parts are obtained from $t\mapsto\max(t,0)$ and $t\mapsto\max(-t,0)$ by functional calculus.

## Idea

For a real spectral value $t$, the difference between the positive parts of $t$ and $-t$ is $t$. The calculus carries this scalar identity back to the algebra.

## Statements

- [Subtracting the negative part from the positive part](subtracting-the-negative-part-from-the-positive.md) (`CFC.posPart_sub_negPart`)

## In Mathlib

- [Monotonicity of the positive part in a commutative algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/Commutative/PosPart.lean#L58 "CStarAlgebra.posPart_mono") (`Analysis/CStarAlgebra/Commutative/PosPart`)
- [Writing arbitrary elements with four nonnegative components](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/SpecialFunctions/PosPart.lean#L60 "CStarAlgebra.exists_sum_four_nonneg") (`Analysis/CStarAlgebra/SpecialFunctions/PosPart`)
