# Array lookup spec invar

(lookup) for an arbitrary invariant array: `a.lookup i` is the
`i`-th element of the array's list, or `none` out of range:
`a.lookup i = (a.toList)[i]?`.
