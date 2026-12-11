# Reflection in a variation graph is equality of letter positions

Let `G` be a string graph,
`π` string paths, `m > 0`, and `p`, `p'` positions with `p + m ≤ |letterPositions G (π i)|` and
`p' + m ≤ |letterPositions G (π i')|`. The variation-graph extension reflects the pair of windows
at `p` of string `i` and at `p'` of string `i'` (`Reflects (vgExtension G) π m i p i' p'`) if and
only if the two windows have the same letter positions,
`(letterPositions G (π i))[p, p + m) = (letterPositions G (π i'))[p', p' + m)`.
