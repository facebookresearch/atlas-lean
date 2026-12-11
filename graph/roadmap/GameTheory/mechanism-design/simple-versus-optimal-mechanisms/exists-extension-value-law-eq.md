# Realizing a raw regular law by a continuous concave curve

Let `μ` be a probability
law supported on `[0, ∞)` with raw curve `g = revenueCurve μ` concave on `(0, 1]`. There exists
a continuous concave `f` on `[0, 1]` with `f 0 = limitAtZero g`. It agrees with `g`
on `(0, 1)` and generates `μ` through `valueLaw`. The conclusion only requires agreement on the
open interval. The witness integrates the right slope of `g` starting from its right limit at zero.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §2.3 for the revenue-quantile curve. This realization connects that convention to the library's raw curve.
