# Subpath compatibility

**Subpath compatibility** (Section 2.1) of a labelling extension `L` on the paths of a string
graph `G`. For every path `p` of `G`, each non-empty interval `[a, b)` of `p` (`a < b ≤ |p|`) is
sent to a non-empty interval `[c, d) = interval p a b` of `spell p` (`c < d ≤ |spell p|`) with
`spell (p[a, b)) = (spell p)[c, d)`, and two such intervals of `p` with the same image are equal
(the map `Ψ_p` is injective).
