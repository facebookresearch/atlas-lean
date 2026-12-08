# Number of agreements in an outcome sequence

The number of indices `i` with
`y_i = y_{i+1}` in a list `y_0, y_1, …` of outcomes: a list of length `L ≥ 1` has `L - 1`
comparisons, and no outcome is compared with anything before the first one.

Marriott and Watrous prefix their measured outcomes `y_1, …, y_L` by the known bit `y_0 = 1`
and count the agreements `z_i = [y_i = y_{i-1}]` for `i = 1, …, L`, so that `y_1` is compared
with `y_0`. This counter compares only the entries of the list it is given: on the measured
history `[true]` it returns `0`, whereas their prefixed list `[true, true]` has one agreement.

## Sources

- C. Marriott and J. Watrous, "Quantum Arthur-Merlin games", Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3, proof of Theorem 3.3.
