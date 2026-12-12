# The event rates of one infected cell of class `i`

**The event rates of one infected cell of class `i`** at target-cell density `h` (Leviyang 2012,
Eq. (2.12) and Table 1, with `b_v = 1`), in the order: infection of a target cell producing a cell
of class `i` (rate `γ h`), infection with an escape mutation producing a cell of class `i + 1`
(rate `μ γ h` if `i < e`, and `0` for the fully escaped class), and death (rate `k_i`). They are
the per-cell rates of the source's Poisson increments `dP(γ E e_v h)`, `dP(μ γ E e_{v'} h)` and
`dP(k_v E e_v)`.

## Sources

- Leviyang (2012), arXiv:1108.0686v1, Table 1 and Eq. (2.12).
