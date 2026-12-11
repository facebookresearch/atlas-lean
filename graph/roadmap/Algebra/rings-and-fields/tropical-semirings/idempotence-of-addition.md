# Min-tropical addition is idempotent

For any linearly ordered set $A$, write $\oplus$ for the tropical addition defined by taking the minimum in $A$. Every element $x$ of the tropical copy satisfies

$$x\oplus x=x.$$

No additive or multiplicative operation on the underlying set is assumed.

## Sources

- D. Speyer and B. Sturmfels, [*Tropical Mathematics*](https://arxiv.org/pdf/math/0408099v1), arXiv:math/0408099v1 (7 August 2004), §1, p. 1, definition of tropical addition by minimum on real numbers with an adjoined infinity. The pinned identity applies on any linearly ordered carrier.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MinTropical.add_self](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Tropical/Basic.lean#L352 "MinTropical.add_self").
