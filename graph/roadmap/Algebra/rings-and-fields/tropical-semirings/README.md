# Tropical semirings

Suppose $(A,+,0_A)$ is a commutative monoid with a linear order and a greatest element $\top$. Assume translations preserve the order, $\top+a=\top$ for all $a$, and translation by each $a\ne\top$ is injective: $a+b=a+c$ implies $b=c$. On the tropical copy of $A$, the following operations and constants give a commutative semiring:

$$x\oplus y=\min(x,y),\qquad x\odot y=x+y,\qquad \mathbf 0=\top,\qquad \mathbf 1=0_A,$$

where the right sides are read in the underlying monoid. No subtraction is assumed, and the construction does not require the two constants to be distinct.

## Idea

Taking the minimum plays the role of addition, and adding underlying values plays the role of multiplication. The additive identity must therefore be the top element, not the element representing ordinary zero.

## Statements

- [The min-plus commutative semiring](commutative-semiring.md)
- [Min-tropical addition selects the smaller value](addition-as-minimum.md)
- [Tropical multiplication adds the underlying values](multiplication-as-addition.md)
- [The value designated as tropical zero](additive-zero.md)
- [The value designated as tropical one](multiplicative-one.md)
- [Min-tropical addition is idempotent](idempotence-of-addition.md)
- [Natural tropical powers are repeated ordinary sums](natural-powers.md)
- [Natural powers distribute over a tropical sum](power-of-a-sum.md)
- [A finite tropical sum is the minimum of the family](minimum-of-a-finite-family.md)
- [A finite tropical product gives an ordinary sum](underlying-sum-of-a-product.md)
- [A tropical product with adjoined infinity detects a zero factor](zero-product-with-adjoined-infinity.md)

## Sources

- D. Speyer and B. Sturmfels, [*Tropical Mathematics*](https://arxiv.org/pdf/math/0408099v1), arXiv:math/0408099v1 (7 August 2004), §1, pp. 1–3, and §2, pp. 3–4.
