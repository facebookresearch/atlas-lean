# Matrix of the tridiagonal system (1.3)

The `j × j` matrix whose entry in row `r` and
column `c` is `aᵣ,ᵣ₋₁` (`conv r`) when `c + 1 = r`, `-aᵣ,ᵣ₊₁` (`-pred r`) when `r + 1 = c`,
`-aᵣᵣ` (`-comp r`) when `c = r`, and `0` otherwise.
