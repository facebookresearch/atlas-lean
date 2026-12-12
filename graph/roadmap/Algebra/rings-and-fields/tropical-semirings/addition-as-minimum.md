# Min-tropical addition selects the smaller value

Let $A$ be a linearly ordered set. Its tropical copy has the same underlying elements; write $u(x)$ for the element of $A$ underlying a tropical element $x$. For tropical addition $\oplus$,

$$u(x\oplus y)=\min\{u(x),u(y)\}.$$

This binary rule requires neither an addition on $A$ nor a greatest element.

## Sources

- D. Speyer and B. Sturmfels, [*Tropical Mathematics*](https://arxiv.org/pdf/math/0408099v1), arXiv:math/0408099v1 (7 August 2004), §1, p. 1, for the minimum rule on the extended real carrier used there. The declaration only needs a linear order.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MinTropical.untrop_add](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Tropical/Basic.lean#L271 "MinTropical.untrop_add").
