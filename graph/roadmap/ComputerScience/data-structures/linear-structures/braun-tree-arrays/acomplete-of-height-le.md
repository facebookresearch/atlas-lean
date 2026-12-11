# Acomplete of height le

Converse direction of the book's Chapter 4 definition of `acomplete`:
`h t ≤ mh t + 1` implies `acomplete t`. The proof uses that the bound is
inherited by children (from the parent's bound), and that the heights of
siblings differ by at most one: a child whose height lagged by two would
force `mh` above `h`, contradicting `minHeight_le_height`.
