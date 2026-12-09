# Feasible birth times of a subtree

Times `t` are feasible for the subtree of `k` with
horizon `h` and orderings `σ` when the subtree's root is born at `t_k = 0` and every clone `i` of
the subtree has `0 ≤ t_i ≤ h` and births in the order `σ i`:
`t_i = t_{σ_{i,0}} ≤ t_{σ_{i,1}} ≤ ⋯ ≤ t_{σ_{i,d_i}}`. For `k = 0` these are the constraints
`t_0 = 0`, `0 ≤ t_i ≤ H` of the source. Equal times are allowed; the likelihood vanishes there.

## Sources

- Tsyvina et al. (2020), PMC7728263, Section 2.1, the constraints after Eq. 2.
