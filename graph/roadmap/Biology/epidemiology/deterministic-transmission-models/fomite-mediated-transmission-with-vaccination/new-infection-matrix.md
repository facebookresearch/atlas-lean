# New Infection Matrix

Formula for the new-infection matrix `F` in coordinates `(E, I, C)`. Only the row for new
exposures is nonzero in general. Its environmental entry uses `hillSlopeAtZero`, which is the
Hill derivative at zero for `n > 0` and `κ > 0`.
