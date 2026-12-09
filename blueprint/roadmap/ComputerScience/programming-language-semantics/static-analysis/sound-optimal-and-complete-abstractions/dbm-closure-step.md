# Dbm Closure Step

The pivot update has `(dbmClosureStep k m) i j = 0` when `i = j`, and
`min (m i j) (m i k + m k j)` otherwise. Addition and minimum are taken in
`WithTop R`, where a `⊤` summand makes the sum `⊤`.
