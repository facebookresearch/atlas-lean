# Centered body

A bundled centered convex body in `ℝⁿ`: a carrier set
that is convex and compact with nonempty ambient interior, whose barycenter is
zero and whose only interior lattice point is the origin. Interior lattice
points are reused from `MathlibExt.Geometry.Convex.interiorLatticePoints`
(an integer vector belongs to them exactly when its coordinatewise real cast
lies in the interior of `K`, by `mem_interiorLatticePoints`); no condition is
placed on boundary lattice points.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, `ComparatorChallenges/F_EhrhartVolumeInequality.lean`, `CenteredBody` (lines 33–39): https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L10-L42
