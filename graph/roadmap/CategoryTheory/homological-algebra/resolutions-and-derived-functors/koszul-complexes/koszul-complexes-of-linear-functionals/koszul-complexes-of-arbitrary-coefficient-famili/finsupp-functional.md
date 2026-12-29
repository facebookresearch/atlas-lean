# Finsupp Functional

Let R be a semiring, I any index type and a : I → R a coefficient family. Let x_a : (I
→₀ R) →ₗ[R] R send v to the finite sum ∑ i, v_i * a_i. The map finsuppFunctional R a is this
linear combination functional; its value on the unit coordinate Finsupp.single i 1 is a_i.
The commutative-ring case used for Koszul complexes is a special case.
