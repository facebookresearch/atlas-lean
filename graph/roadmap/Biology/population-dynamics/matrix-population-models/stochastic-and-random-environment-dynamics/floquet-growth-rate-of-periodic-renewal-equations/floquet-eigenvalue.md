# Floquet Eigenvalue

The Floquet value: the infimum `sInf (floquetLevels T c)` of the admissible levels, with no
periodic eigenelements assumed. Lean's `sInf` is `0` when the level set is empty or unbounded
below, so this is a finite growth value only under `FiniteFloquetValue T c`.
