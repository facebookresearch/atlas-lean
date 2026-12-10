# Evaluate Adjusted Score

Evaluate a variant after precomputing `B = (Xᵀ W X)⁻¹ Xᵀ W`, residuals and weights.
The covariate coefficients and adjusted genotype are each computed once and stored.
The final multiplication, square root and division each cost one arithmetic operation.
