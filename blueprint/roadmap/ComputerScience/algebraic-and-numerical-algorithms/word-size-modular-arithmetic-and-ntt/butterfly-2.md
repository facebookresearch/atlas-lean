# Butterfly

Harvey's modified Shoup butterfly on natural-number inputs `X` and `Y`, with word base `β`,
modulus `p`, twiddle factor `W`, and supplied precomputed word `W'`. The returned registers are:

* `difference`: `t = (X + 2p) - Y`, with truncated subtraction in `ℕ`;
* `quotient`: the high word `q = ⌊W' * t / β⌋`;
* `sum`: `X + Y - 2p` if `2p ≤ X + Y`, and `X + Y` otherwise;
* `twiddled`: `((W * t) % β - (q * p) % β) % β`, computed in `ℤ` and converted to `ℕ`.
  For positive `β`, the final remainder wraps the difference of the low words into `[0, β)`.

Under the hypotheses of `butterfly_correct`, the difference is positive and both outputs are
redundant residues in `[0, 2p)`.
