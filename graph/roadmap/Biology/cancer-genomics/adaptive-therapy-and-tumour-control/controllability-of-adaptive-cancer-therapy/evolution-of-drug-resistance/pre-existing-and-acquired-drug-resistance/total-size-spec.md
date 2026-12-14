# Nadir, relapse and identifiability of the biexponential model

**Nadir, relapse and identifiability of the biexponential model** (the model of Misale et al.
2015, Results, Equation (1)). Let `V(t) = totalSize a b c d t = a * exp (b * t) + c * exp (d * t)`
with `0 < a`, `b < 0`, `0 ≤ c` and `0 < d`. Then:

1. without pre-existing resistant cells, `c = 0`, the total size is `V(t) = a * exp (b * t)`; it
   is strictly decreasing on `[0, ∞)` and tends to `0` as `t → ∞`, so there is no relapse;
2. `V` is strictly convex on `[0, ∞)`;
3. if `0 < c * d < a * |b|`, then `t* = log (a * |b| / (c * d)) / (d - b)` is positive and `V`
   has its unique minimum on `[0, ∞)` at `t*`: `V(t*) < V(t)` for every `t ≥ 0` with `t ≠ t*`;
   `V` is strictly decreasing on `[0, t*]` and strictly increasing on `[t*, ∞)`, and `V` is
   asymptotically equivalent to `c * exp (d * t)` as `t → ∞`;
4. if `c * d ≥ a * |b|`, then `V` is strictly increasing on `[0, ∞)`;
5. if `0 < c * d < a * |b|`, then a time course of `V` that contains both the decline and the
   regrowth determines the initial resistant fraction `c / (a + c)` and the rates `b` and `d`:
   for any `a' > 0`, `b' < 0`, `c' ≥ 0`, `d' > 0` and `T > t*`, if
   `totalSize a' b' c' d' t = V(t)` for every `t ∈ [0, T]`, then `c' / (a' + c') = c / (a + c)`,
   `b' = b` and `d' = d`.
