# Occupancy probability of a phase

Let `W 0, …, W l` be independent real random variables on
a probability space, `W i` exponential of rate `u i > 0`, the rates `u 0, …, u l` being pairwise
distinct, and let `τ_j = W 0 + ⋯ + W (j - 1)` (so `τ_0 = 0`). Then for every `t ≥ 0`

$$P(\tau_l \le t < \tau_{l+1}) = \Big(\prod_{i=0}^{l-1} u_i\Big) \sum_{i=0}^{l}
\frac{e^{-u_i t}}{\prod_{j \le l,\ j \ne i} (u_j - u_i)} = p_l(t).$$

## Sources

- R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2, Equations (A5) and (A6).
