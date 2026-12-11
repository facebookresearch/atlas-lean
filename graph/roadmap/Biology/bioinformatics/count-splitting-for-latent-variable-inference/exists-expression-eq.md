# The surrogate variable model in terms of surrogate variables

**The surrogate variable model in terms of surrogate variables** (Leek and Storey 2007). The
model with `L` unmodeled factors `g ℓ` and coefficients `γ ℓ i` is the same model with `K ≤ L`
(and `K ≤ n`) orthonormal surrogate variables `h k` and coefficients `lam k i` in their place:

`μ i + f i (y j) + ∑ ℓ, γ ℓ i * g ℓ j + e i j = μ i + f i (y j) + ∑ k, lam k i * h k j + e i j`

for all genes `i` and arrays `j`.
