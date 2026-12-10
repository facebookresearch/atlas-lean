# Is Admissible

An admissible activation with enzyme budget `E` and target flux `V`: a final time `T > 0`;
a piecewise continuous control `u` on `[0, T]` with `uᵢ(t) ≥ 0` and `∑ᵢ uᵢ(t) ≤ E`; and a state
`x`, continuous and nonnegative on `[0, T]`, with `x(0) = 0`, whose balance terms
`v_{j-1} - v_j` (where `vᵢ = wᵢ(xᵢ) uᵢ`) are integrable on `[0, T]` and satisfy
`x_j(t) = ∫₀ᵗ (v_{j-1}(s) - v_j(s)) ds` for `t ∈ [0, T]` and `j = 1, …, n`; and at the end
`wᵢ(xᵢ(T)) > 0` for every reaction and `∑ᵢ V / wᵢ(xᵢ(T)) ≤ E`. The integral form allows jumps
in the control; by continuity `x(T)` is the left limit `x(T⁻)`.
