# Envelope allocation

`Q t` for `t ∈ S`; for `t ∉ S`, the infimum of the right secant
slopes `(menuUtility S Q P t' - menuUtility S Q P t) / (t' - t)` over `t' > t` (the real `sInf`,
which is `0` if these slopes are not bounded below). When `Q ∈ [0, 1]` on `S` and the options are
incentive compatible among the types of `S`, it is the right derivative of the menu utility at
every `t ∉ S` (`hasDerivWithinAt_menuUtility`).
