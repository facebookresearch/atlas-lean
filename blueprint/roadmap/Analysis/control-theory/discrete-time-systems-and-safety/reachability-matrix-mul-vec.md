# Action of the reachability matrix

Over a semiring, multiplying the matrix with `N`
blocks by a vector `v` indexed by time block and input coordinate gives the sum of
`(A ^ j * B) *ᵥ (fun a => v (j, a))` over `j : Fin N`. For `N = 0` the sum is zero.
