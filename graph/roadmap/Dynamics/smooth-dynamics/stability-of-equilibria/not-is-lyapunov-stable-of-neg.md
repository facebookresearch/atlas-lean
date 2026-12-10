# Instability from the sign of `F` below a zero

Let `F` be locally Lipschitz, `b < a`,
`F b = F a = 0` and `F < 0` on `(b, a)`. For the solutions of `x' = F(x)` on `[0, ∞)`, `a` is not
Lyapunov stable for the solutions starting in any set `D ⊇ (b, a)`: solutions starting in `(b, a)`
exist (`exists_forall_hasDerivAt_mem_Icc`) and tend to `b` (`tendsto_of_forall_mem_Ioc_neg`).
