# The regular scalar-power comparison is the unit equivalence

For a commutative semiring $R$ and any set $A$, $\chi_R^A:R\otimes_RR^A\to R^A$ is the tensor unit equivalence. In particular it is bijective.

## Proof sketch

On $r\otimes a$, scalar comparison gives $(a(i)r)_i$, while the left tensor unit gives $(ra(i))_i$. They coincide by commutativity. Extend from pure tensors; the tensor unit is a linear equivalence.

## Depends on

- [The scalar-power tensor comparison](../tensor-tests/scalar-power-tensor-comparison.md)

## Proof depends on

- [Induction on pure tensors and addition](../tensor-tests/tensor-product-pure-additive-induction.md)
- [The left tensor unit equivalence](../tensor-tests/left-tensor-unit.md)

## Sources

- The mathlib Community, mathlib4 at the pinned revision — [source construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Pi.lean#L134); the comparison or finite-list consequence follows from the explicit construction and proof inputs above.
