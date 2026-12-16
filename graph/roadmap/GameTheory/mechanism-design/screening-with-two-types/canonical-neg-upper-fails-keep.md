# Keep-column obstruction to a negative net low normalization weight

In the canonical
full-simplex LP, any vector with `y(N⁺(L)) - y(N⁻(L)) < 0` violates the low keep-column dual
inequality `z_Lk` (`colPerm 1`). This holds whatever the signs of the entries: both a negative
upper weight `y(N⁺(L)) < 0` with `y(N⁻(L)) = 0` and the nonnegative pair
`(y(N⁺(L)), y(N⁻(L))) = (0, 1)` fail this column. The sign condition `y ≥ 0` is a separate
requirement.
