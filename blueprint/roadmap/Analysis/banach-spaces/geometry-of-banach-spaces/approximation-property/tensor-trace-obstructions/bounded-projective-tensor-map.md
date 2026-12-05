# Bounded maps on completed projective tensors

Let X_1,X_2,Y_1,Y_2 be Banach spaces over the same K=R or C. For bounded linear T:X_1→Y_1 and U:X_2→Y_2, there is a unique bounded linear T tensor_pi U:X_1 completed-projective-tensor X_2→Y_1 completed-projective-tensor Y_2 sending x tensor y to Tx tensor Uy. Its norm is at most||T||||U||.

## Construction

Use the algebraic tensor map on the underlying linear maps. For every finite decomposition z=sum x_j tensor y_j, the image projective norm is at most||T||||U||sum||x_j||||y_j||. Taking infima gives the bound. The completed target is Banach, so extend from the dense algebraic tensor; uniqueness follows by density. The construction applies to range-valued operators and subspace inclusions without asserting that a tensorized inclusion is injective.

## Depends on

- [Projective tensor products of Banach spaces](../../../tensor-products/banach-projective-tensor-product.md)
- [Real and complex Banach-space conventions](../../../normed-spaces/real-or-complex-banach-space.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica147 (1981),89–108 — [source edition](https://doi.org/10.1007/BF02392870), Projective norm and completion, printed p90; induced finite-rank tensor maps in the criterion proof, pp91–92.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Map.lean), TensorProduct.map at56 and its pure-tensor formula; bounded extension proved from the projective-norm definition.
