# Linearization of bilinear maps

For R-modules M,N,G over a commutative semiring R, R-bilinear maps M×N→G correspond bijectively to R-linear maps M tensor_R N→G, through b(m,n)=linearize(b)(m tensor n).

## Proof sketch

Lift the free additive-monoid map through the quotient: additivity, balance and commutativity make it respect every generating relation. Tensor induction proves uniqueness; the lift and curry operations are inverse.

## Depends on

- [Tensor products of modules](tensor-product.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basic.lean), TensorProduct.liftAddHom, lift, lift.unique and lift.equiv, lines57–76,122–141 and187–197.
