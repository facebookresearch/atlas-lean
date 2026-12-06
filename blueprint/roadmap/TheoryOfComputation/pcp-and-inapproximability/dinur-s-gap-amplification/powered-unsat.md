# Unsatisfiability of the powered graph

`poweredUnsat G t` is the infimum over labelings
`a : V → PoweredAlphabet d t S` of the fraction of pairs `(u, w)`, with `w : Fin t → Fin d` a
`t`-step port walk from `u`, for which
`poweredConstraint G t u (walkEnd G t u w) (a u) (a (walkEnd G t u w))` fails; there are
`#V * d ^ t` such pairs, one for each edge of `G^t`.
