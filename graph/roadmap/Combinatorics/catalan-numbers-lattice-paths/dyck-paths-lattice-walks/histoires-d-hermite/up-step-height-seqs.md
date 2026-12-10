# Up Step Height Seqs

The sequences `(y₀, …, y_{n-1})` of positive integers with `y₀ = 1` and `yᵢ₊₁ ≤ yᵢ + 1`
(`DyckWord.mem_upStepHeightSeqs`); each `yᵢ` is at most `i + 1`, which makes the set finite.
Disanto and Rosenberg (eq. 3) encode each Dyck path of semilength `n` by the sequence of its
up-step heights, one of these sequences; that path-by-path encoding is not proved here. What is
proved is its counting form, `DyckWord.sum_prod_upStepHeight`: a sum over these paths of a product
over their up-step heights equals the same sum over these sequences.
