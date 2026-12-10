# Gad

The gadgets of an edge list, with gadget vertices allocated from `c` on, three per edge:
`c, c + 1, c + 2` for the first edge, then from `c + 3`. They are fresh when every endpoint of the
list is below the starting `c`.
