# Occurrence Count

Count the boundaries `i` of the text `s` at which `p` is a prefix of `s.drop i`.
Overlapping starts count separately. In particular, the empty pattern occurs at all
`s.length + 1` boundaries.
