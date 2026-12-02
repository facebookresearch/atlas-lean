# Instances of MOON-OR-SUN

An instance: a pair of the number `R` of rooms and a list of rows, each a list of pairs
`(room, mark)` of natural numbers, entry `c` of row `r` describing cell `(r, c)`, with mark `0`
(empty), `1` (moon) or `2` (sun). In a well-formed instance the rows form a grid, with at least
one row and one column and rows of equal length, every room index is below `R` and every mark is
at most `2`, and each room `0, …, R - 1` is a nonempty connected set of cells.
