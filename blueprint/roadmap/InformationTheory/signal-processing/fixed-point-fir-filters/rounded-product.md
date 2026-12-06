# Rounded Product

The wide product of `a` and `b` rounded at scale `2 ^ q` in the `2 * w`-bit register: unchanged
when `q = 0`; for `q ≥ 1`, add the `2 * w`-bit word `2 ^ (q - 1)` with wraparound, then shift
arithmetically right by `q`. This is half-up rounding of every product when `q ≤ 2 * w - 2`.
