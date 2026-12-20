# Natural powers distribute over a tropical sum

Let $(A,+,0_A)$ be a linearly ordered additive monoid. Assume that for each fixed $a$ the translations $b\mapsto a+b$ and $b\mapsto b+a$ both preserve weak inequalities. Tropical addition $\oplus$ takes the smaller of two values, and tropical multiplication uses the monoid addition. For all tropical $x,y$ and every natural number $n$,

$$(x\oplus y)^{\odot n}=x^{\odot n}\oplus y^{\odot n}.$$

This includes $n=0$. The monoid need not be commutative and the order need not have a greatest element.

## Sources

- D. Speyer and B. Sturmfels, [*Tropical Mathematics*](https://arxiv.org/pdf/math/0408099v1), arXiv:math/0408099v1 (7 August 2004), §1, p. 3, the all-powers observation illustrated by the cubic identity for real min-plus arithmetic. The pinned statement uses monotonicity on both sides, without requiring additive commutativity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MinTropical.add_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Tropical/Basic.lean#L568 "MinTropical.add_pow").
