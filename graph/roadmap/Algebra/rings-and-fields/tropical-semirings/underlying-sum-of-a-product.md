# A finite tropical product gives an ordinary sum

Let $(A,+,0_A)$ be a commutative additive monoid. Let $S$ be a finite subset of an arbitrary set $J$, and let $f$ send each $i\in J$ to an element of the tropical copy of $A$. If $u$ reads its underlying value, then

$$u\!\left(\mathop{\bigodot}_{i\in S} f(i)\right)=\sum_{i\in S}u(f(i)).$$

For $S=\varnothing$, the tropical product is tropical one, whose value is $0_A$. No order or greatest element is required for this product formula.

## Sources

- D. Speyer and B. Sturmfels, [*Tropical Mathematics*](https://arxiv.org/pdf/math/0408099v1), arXiv:math/0408099v1 (7 August 2004), §2, pp. 3–4, the interpretation of a tropical monomial as a sum with repetitions, and §1, pp. 2–3, for the multiplicative identity. The pinned formula permits an arbitrary commutative additive monoid and the empty product.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MinTropical.untrop_prod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Tropical/BigOperators.lean#L74 "MinTropical.untrop_prod").
