# Is Semistable

Slope semistability of a vector bundle `E` of positive rank `r` on a smooth
integral proper curve: every saturated subbundle of rank `0 < s < r`, that is an
actual monomorphism `F ⟶ E` from a vector bundle of rank `s` whose cokernel is a
vector bundle of rank `r - s`, has slope at most the slope of `E`.

Of the curve instances the body uses only `[IsProperCurve f]`, for `slope`. The instances
`_smooth` and `_integral` are kept because they fix the setting in which this test is
semistability: on a reducible nodal curve `X₁ ∪ X₂`, a line bundle of very unbalanced bidegree is
destabilised by a subsheaf supported on `X₁`, which has no constant rank, while this test is
vacuous for `r = 1`.
