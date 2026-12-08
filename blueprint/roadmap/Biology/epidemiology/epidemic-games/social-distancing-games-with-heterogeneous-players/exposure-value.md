# Exposure value function of the social distancing best-response problem

For an exposure
level `A`, `exposureValue r uMin uMax I ubar A` is the infimum in `EReal` of `-∑ k, u k * ubar k`
over the action vectors `u` with every `u k ∈ [uMin, uMax]` and `∑ k, u k * I k = A / r`. The
infimum of the empty set is `⊤`, so the value is `⊤` when no such action exists; `A / r` is
Lean's division, with `A / 0 = 0`.

## Sources

- I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, Dynamic Games and Applications 12 (2022), 214–236, Equation (10).
