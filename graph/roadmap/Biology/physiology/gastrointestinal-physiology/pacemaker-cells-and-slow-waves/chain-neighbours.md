# Chain Neighbours

The neighbours of `i` in a chain of `N` cells without wraparound: the indices `j : Fin N` with
`j.val + 1 = i.val` or `i.val + 1 = j.val`. Lean index `i` labels cell `i.val + 1` when the cells
are numbered from 1.
