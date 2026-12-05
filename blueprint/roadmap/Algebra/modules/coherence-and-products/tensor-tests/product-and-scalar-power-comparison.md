# The scalar comparison is the product comparison followed by unit maps

For a commutative ring $R$, an $R$-module $M$ and any set $A$, composing $\Pi_M$ for the constant family $R$ with the coordinatewise unit equivalences $M\otimes_RR\cong M$ gives $\chi_M^A$.

## Proof sketch

On a pure tensor $m\otimes a$, both maps give $(a(i)m)_i$. Extend by tensor induction. The right tensor unit equivalences and their coordinatewise product have explicit inverses, so bijectivity or surjectivity transfers between the two comparisons.

## Depends on

- [The tensor comparison with an arbitrary product](arbitrary-product-tensor-comparison.md)
- [The scalar-power tensor comparison](scalar-power-tensor-comparison.md)
- [module](../../module.md)

## Proof depends on

- [The right tensor unit equivalence](right-tensor-unit.md)
- [Induction on pure tensors and addition](tensor-product-pure-additive-induction.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21163), 059J–059K.
- Mathlib: [`TensorProduct.piRightHom_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Pi.lean#L58) and [`TensorProduct.piScalarRightHom_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Pi.lean#L138).
