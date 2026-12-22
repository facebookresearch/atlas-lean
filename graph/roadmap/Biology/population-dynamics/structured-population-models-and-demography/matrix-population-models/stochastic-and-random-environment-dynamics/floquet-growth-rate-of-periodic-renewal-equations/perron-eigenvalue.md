# Perron Eigenvalue

The Perron value of an autonomous renewal system: the infimum `sInf (perronLevels c)`.
Lean's `sInf` is `0` when the level set is empty or unbounded below, so this is a finite growth
value only under `FinitePerronValue c`.
