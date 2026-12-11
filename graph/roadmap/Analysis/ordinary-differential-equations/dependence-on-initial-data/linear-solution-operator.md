# Linear Solution Operator

The solution operator of the linear equation `w' = A (t, x) w`, `w (t₀) = v`: the limit of
the Picard iterates `linearPicardIterate A t₀ m (t, x)` as `m → ∞`, taken with `limUnder`, so
that its value is arbitrary where the iterates do not converge. When `E` is complete, `S` is
compact, `t₀ ∈ [a, b]` and `A` is continuous on `[a, b] ×ˢ S`, the iterates converge uniformly
on `[a, b] ×ˢ S` (`ODE.tendstoUniformlyOn_linearPicardIterate`).
