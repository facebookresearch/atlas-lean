# Coeff charpoly Rev succ mul eq neg sum

Newton's trace recurrence for the coefficients of the reversed characteristic polynomial:
for `d ≥ 1`, writing `cᵢ` for the coefficients of `charpolyRev`,
`d * c_d = -∑_{i + j = d - 1} cᵢ * tr (D ^ (j + 1))`.
The successor index ranges over all positive degrees, including those above the matrix size.
