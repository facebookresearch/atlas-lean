# Mono AP guarantee set

The set of natural numbers that guarantee a monochromatic arithmetic progression.

A number `N` belongs to this set if, for a number of colours `r` and an arithmetic
progression length `k`, every colouring `Finset.Icc 1 N → Fin r` of `{1, ..., N}` (not
necessarily using every colour) contains a monochromatic arithmetic progression of length
`k`. A monochromatic progression needs a colour, so for `r = 0` the condition fails at
`N = 0` and holds vacuously for every `N > 0`.
