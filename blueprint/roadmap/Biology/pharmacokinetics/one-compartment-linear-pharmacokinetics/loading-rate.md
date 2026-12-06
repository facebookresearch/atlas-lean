# Loading infusion rate

The constant supply rate `M₀ s₋ / (1 - e^{-M₀ t₀})` whose
concentration reaches the floor `s₋` exactly at the loading time `t₀`
(`drugConcentration_loadingRate`). With Lean's `x / 0 = 0` it is `0` when `e^{-M₀ t₀} = 1`; in the
model `M₀ > 0` and `t₀ > 0`.

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), proof of Theorem 1, https://doi.org/10.48550/arXiv.2407.08345.
