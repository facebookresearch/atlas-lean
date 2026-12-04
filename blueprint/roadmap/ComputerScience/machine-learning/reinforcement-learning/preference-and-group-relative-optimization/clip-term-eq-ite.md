# Piecewise form of the terms of the PPO clipped surrogate

Let $\epsilon \ge 0$, and let
$r$ and $\hat A$ be real numbers, a ratio and an advantage estimate. The term
$\min(r \hat A, \mathrm{clip}(r, 1-\epsilon, 1+\epsilon)\, \hat A)$ of the clipped surrogate
objective (`clippedSurrogate`), where $\mathrm{clip}(u, a, b) = \min(\max(u, a), b)$, equals
$(1-\epsilon)\hat A$ when $r \le 1-\epsilon$ and $\hat A < 0$, equals $(1+\epsilon)\hat A$ when
$r \ge 1+\epsilon$ and $\hat A > 0$, and equals $r \hat A$ otherwise.

## Sources

- Y. Wang, H. He and X. Tan, *Truly Proximal Policy Optimization*, Proceedings of the 35th Conference on Uncertainty in Artificial Intelligence (UAI 2019), PMLR 115, Section 4, equations (4), (5), (7a) and (7b), which take $0 < \epsilon < 1$.
