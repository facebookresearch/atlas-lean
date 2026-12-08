# Binomial likelihood of the shared count

Let `0 ≤ t_j ≤ t_k` with `t_k > 0`, and let the
arrival times `U_1, …, U_{n_k}` of the `n_k` mutations of the founder cell of lesion `k` be
independent measurable random variables, each uniform on `[0, t_k]`. Then the number
`n_j = #{i | U_i < t_j}` of them that arose before the common ancestor's birth at age `t_j` has the
binomial law `Bin(n_k, t_j / t_k)`.

## Sources

- Labidi-Galy et al. (2017), Methods, “Estimating an evolutionary timeline”.
