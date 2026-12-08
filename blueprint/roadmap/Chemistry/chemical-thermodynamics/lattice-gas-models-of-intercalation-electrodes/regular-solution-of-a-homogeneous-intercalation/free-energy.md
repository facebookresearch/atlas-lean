# Free Energy

Free energy per site of a homogeneous intercalation host, relative to a linear reference:
`Ω x(1-x) + k_B T [x log x + (1-x) log(1-x)]`. The physical parameters are `k_B > 0`, `T > 0`,
`Ω ∈ ℝ` and `0 ≤ x ≤ 1`, including pure phases by `0 log 0 = 0`. Outside the physical interval,
the formula uses Lean's total logarithm: `Real.log x = Real.log |x|` and `Real.log 0 = 0`.
Setting `Ω = 0` gives the ideal lattice gas.
