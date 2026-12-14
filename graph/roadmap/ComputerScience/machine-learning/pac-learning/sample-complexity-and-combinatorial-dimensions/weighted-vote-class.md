# Weighted Vote Class

The class of weighted votes over base class `B` with exactly `T` voters.

A classifier is given by weights `w : Fin T → ℝ` (arbitrary reals, including
negative and zero) and hypotheses `h : Fin T → α → Bool` with each `h t ∈ B`
(possibly repeated), both fixed for the entire classifier. On input `x` the
score is `∑ t, w t * v t` where `v t = +1` if `h t x = true` and `-1`
otherwise; the classifier outputs `true` iff `0 < score`, hence `false` on
ties. No intercept term.
