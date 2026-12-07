# Rerooting rotation of a tour

For a list `l` and a vertex `x`: if `l` starts with
`x`, the rotation is `l` itself. Otherwise, with `i = l.idxOf x` the position of the first
occurrence of `x` in `l` (`i = l.length` if `x` does not occur), it is the entries of `l` from
position `i` on, then the entries at positions `1, …, i - 1`, then `x`. When `x` occurs in a
closed tour, this starts and ends the tour at `x`; when `x` does not occur in a list that
does not start with `x`, the result is `l.tail ++ [x]`.
