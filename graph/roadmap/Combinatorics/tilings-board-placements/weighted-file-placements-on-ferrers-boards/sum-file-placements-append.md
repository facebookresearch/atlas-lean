# Sum file Placements append

If `b` has `n` columns, summing `v` over file placements on `b ++ [h]` equals the
sum of $v(F) + \sum_{r\lt h} v(F \cup \{(n,r)\})$ over file placements $F$ on `b`.
