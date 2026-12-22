# Tropical multiplication adds the underlying values

Let $A$ be a set with a binary operation written $+$. Write $u(x)$ for the value in $A$ of an element $x$ of its tropical copy. The binary tropical product $\odot$ satisfies

$$u(x\odot y)=u(x)+u(y).$$

The summands occur in this order. No order on $A$, associativity, commutativity or zero is needed for the binary operation itself.

## Sources

- D. Speyer and B. Sturmfels, [*Tropical Mathematics*](https://arxiv.org/pdf/math/0408099v1), arXiv:math/0408099v1 (7 August 2004), §1, p. 1, the product rule for extended real values. The displayed declaration uses only a binary operation.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MinTropical.untrop_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Tropical/Basic.lean#L389 "MinTropical.untrop_mul").
