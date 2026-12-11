# Closest Time

For each of the swap, short-block-move, and block-interchange metrics, one finite-state
deterministic machine decides CLOSEST on every word within
`poly(|w|) * (d + 2)^(c * (d + 1))` steps, for a constant `c` and the encoded radius `d`.
The shifts include `d = 0,1` without changing the `O*(d^{O(d)})` bound. Unlike a decision kernel,
this assertion puts no polynomial-in-`d` bound on any reduced input. The proof here implements the
algorithms in the finite multitape model.

## Sources

- Cunha, Sau and Souza, *On the parameterized complexity of the median and closest problems under some permutation metrics*, doi:10.1186/s13015-024-00269-z, Theorem 5.3.
