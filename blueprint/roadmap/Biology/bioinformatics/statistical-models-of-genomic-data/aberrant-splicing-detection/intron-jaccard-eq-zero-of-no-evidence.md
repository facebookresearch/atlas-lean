# No evidence

When no split read maps to an intron with donor `d` or with acceptor `a`
and no non-split read spans the boundary at `d` or at `a`, the ratio `|D ∩ A| / |D ∪ A|` is
`0 / 0`, which is undefined, and `intronJaccard` takes Lean's value `0` for it.
