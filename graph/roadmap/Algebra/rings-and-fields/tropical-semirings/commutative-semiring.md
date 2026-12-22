# The min-plus commutative semiring

Suppose $(A,+,0_A)$ is a commutative monoid with a linear order and a greatest element $\top$. Assume translations preserve the order, $\top+a=\top$ for all $a$, and translation by each $a\ne\top$ is injective: $a+b=a+c$ implies $b=c$. On the tropical copy of $A$, the following operations and constants give a commutative semiring:

$$x\oplus y=\min(x,y),\qquad x\odot y=x+y,\qquad \mathbf 0=\top,\qquad \mathbf 1=0_A,$$

where the right sides are read in the underlying monoid. No subtraction is assumed, and the construction does not require the two constants to be distinct.

## Sources

- D. Speyer and B. Sturmfels, [*Tropical Mathematics*](https://arxiv.org/pdf/math/0408099v1), arXiv:math/0408099v1 (7 August 2004), §1, pp. 1–3, for the concrete semiring of real values with positive infinity adjoined, including its distributive law and identities. The declaration uses the ordered monoid hypotheses stated above.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MinTropical.instCommSemiring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Tropical/Basic.lean#L581 "MinTropical.instCommSemiring").
