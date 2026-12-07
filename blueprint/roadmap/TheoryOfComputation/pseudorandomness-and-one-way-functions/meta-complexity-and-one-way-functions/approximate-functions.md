# Approximate Functions

A finite-key approximation to an arbitrary distribution on Boolean functions.
Enumerate the functions and sample their cumulative distribution at the grid
`k / 2^(2^n+n+1)`, choosing the first cumulative mass strictly above that point.
The default is unreachable because the total mass is one. The statistical
distance from the original distribution is at most `2^(-n-1)`: there are
`2^(2^n)` outcomes and each cumulative rounding error is less than one grid step.
No computability condition is imposed on the distribution or this approximation.
