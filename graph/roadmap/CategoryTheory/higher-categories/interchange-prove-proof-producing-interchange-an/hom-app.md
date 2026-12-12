# Hom App

Infer the `Quiver.Hom` type of a 1-cell or 2-cell expression `e`.
Returns `some homType` up to WHNF when `e` has form `a ⟶ b`, else `none`. Shared
with `Normalized` for endpoint extraction.
