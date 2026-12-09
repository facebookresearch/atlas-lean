# Coupled Map

Reproduction by the Allee map `f = alleeMap r A K` in each patch, followed by symmetric
dispersal of a fraction `d` between the two patches:
`(x, y) ↦ ((1 - d) * f x + d * f y, d * f x + (1 - d) * f y)`.
