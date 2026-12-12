# Likelihood Formula

The likelihood of `k` ordered reads of which the first `l` report reference: `1 / m ^ k`
times the product, over reads `j` with `j.val < l`, of `(m - g) ε j + g (1 - ε j)` and the
product, over reads `j` with `l ≤ j.val`, of `(m - g) (1 - ε j) + g ε j`, computed in `ℝ`.
