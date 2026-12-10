# State of the reduced mumps model

A state lists the infected compartments first,
`x (.inl (.inl 0)) = E`, `x (.inl (.inr 0)) = I` and `x (.inl (.inr 1)) = L`, and then the
uninfected ones, `x (.inr 0) = S` and `x (.inr 1) = V`: the block order of the next-generation
matrix.

## Sources

- Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (2).
