# Scalar-power comparison is natural in the module

For every $R$-linear $f:M\to N$ over a commutative ring and every set $A$, $\chi_N^A\circ(f\otimes1)=f^A\circ\chi_M^A$.

## Proof sketch

Both sides send $m\otimes a$ to $(a(i)f(m))_i$ by linearity of $f$. Extend from pure tensors.

## Depends on

- [The scalar-power tensor comparison](scalar-power-tensor-comparison.md)
- [module](../../module.md)

## Proof depends on

- [Induction on pure tensors and addition](tensor-product-pure-additive-induction.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21206), 059K commuting diagram.
- Mathlib: [`TensorProduct.piScalarRightHom_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Pi.lean#L138).
