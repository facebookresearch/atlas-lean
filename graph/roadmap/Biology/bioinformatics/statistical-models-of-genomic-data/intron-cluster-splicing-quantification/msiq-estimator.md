# The MSIQ estimator

For `λ`, draws `X t = (Z^{(t)}, E^{(t)})` and a number `T` of draws,

$$\hat\alpha^{\mathrm{MSIQ}}_j = \frac1T \sum_{t=1}^T \alpha^{(t)}_j,$$

with `α^{(t)} = ReadData.consistentDraw λ Z^{(t)} E^{(t)}`, and `0` for `T = 0`.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.6, the estimator `α̂^MSIQ`.
