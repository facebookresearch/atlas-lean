# Charged token insertion

`addToken s t x` returns `s.addToken t x`, which adds `t` to
`x.sol` and `(t, x)` to the work-list unless `t` is already in `x.sol`. The charge is `1` when
`t` is already in `x.sol` (one membership test) and `5` otherwise (the test and the updates of
the membership table, the enumeration and the work-list).
