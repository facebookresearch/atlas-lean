# Incidences of a traversed arc

A step `(e, b)` of a walk traverses the arc `e` of a
bidirected graph forwards when `b = true` and backwards when `b = false`;
`G.traverse (e, b)` is the pair of the incidence it leaves and the incidence it enters:
`(fst e, snd e)` forwards and `(snd e, fst e)` backwards.
