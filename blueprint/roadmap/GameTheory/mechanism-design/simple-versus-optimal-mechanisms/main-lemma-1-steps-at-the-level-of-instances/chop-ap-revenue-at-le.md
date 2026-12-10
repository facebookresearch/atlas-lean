# Instance-level AP feasibility for the chop step

Let `ν i` be probability measures, `r`
be concave and continuous on `[0, 1]` with `r(0) ≥ 0`, `0 < a < 1`, monotone on `[0, a]`, linear
from `(a, r(a))` to `(1, 0)`, `r₀ ≥ 0`, and `r(a) - r(0) ≤ a * (1 + r₀)`. Then for every price
`p > 1`, replacing `(equalRevenueLaw r₀, valueLaw r)` by `(equalRevenueLaw (r₀ + r 0), valueLaw
(chop r a))` does not increase `apRevenueAt`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.2, proof of Lemma 6 (sufficient condition for the AP-feasibility step; the stated lemma concerns the initial right derivative in a worst-case instance).
