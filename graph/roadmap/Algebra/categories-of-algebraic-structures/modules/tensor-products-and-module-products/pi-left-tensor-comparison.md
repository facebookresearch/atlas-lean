# Pi Left Tensor Comparison

Product-on-the-left comparison with the tensor factor on the right.

For any `U`, tensor each product projection with `U` to define `(∏ i : ι, N i) ⊗_R U →ₗ[R] ∏ i
: ι, N i ⊗_R U`. On a pure tensor it gives the family `i ↦ x i ⊗ u`. For finite `ι`,
this is the linear map underlying Mathlib's `TensorProduct.piLeft`.
