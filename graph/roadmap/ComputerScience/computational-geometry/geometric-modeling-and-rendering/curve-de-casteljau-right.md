# Subdivision, right part

The edge `c^n_0, c^(n-1)_1, ..., c^0_n` of the de Casteljau
triangle at `s`, whose `j`-th point is `deCasteljau s (fun i => c (i + j)) (n - j)`, is the
control polygon of `t ↦ p (s + (1 - s) * t)`, where `p` is the Bézier curve of `c 0, ..., c n`.
The identity holds for all real `s` and `t`; for `s ∈ (0,1)` and `t ∈ [0,1]` it describes the
part of `p` over `[s, 1]`.
