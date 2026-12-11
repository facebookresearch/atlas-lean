# Natural tropical powers are repeated ordinary sums

Let $(A,+,0_A)$ be an additive monoid, not necessarily commutative. For $a\in A$, write $\tau(a)$ for its copy in min-tropical notation. For $a\in A$ and $n\in\mathbb N$, one has

$$\tau(n\mathbin{\cdot}a)=\tau(a)^{\odot n}.$$

Here $n\mathbin{\cdot}a$ is the ordinary sum of $n$ copies of $a$, while the right side is the $n$th power for tropical multiplication. For $n=0$, the underlying sum is $0_A$ and the power is tropical one. No order on $A$ is needed.

## Sources

- D. Speyer and B. Sturmfels, [*Tropical Mathematics*](https://arxiv.org/pdf/math/0408099v1), arXiv:math/0408099v1 (7 August 2004), §2, pp. 3–4, the interpretation of repeated tropical factors as repeated addition in an ordinary linear form. The declaration concerns natural powers over any additive monoid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MinTropical.trop_nsmul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Tropical/Basic.lean#L475 "MinTropical.trop_nsmul").
