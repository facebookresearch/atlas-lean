# The Euler integral is Mathlib's hypergeometric function inside the unit disc

For `s > 0`
and `|z| < 1`, `euler2F1One s z = ₂F₁(1, s; 1 + s; z)`, where the right side is Mathlib's
`ordinaryHypergeometric 1 s (1 + s) z`, the sum of the series
`∑_n (1)_n (s)_n / ((1 + s)_n n!) z^n`.
