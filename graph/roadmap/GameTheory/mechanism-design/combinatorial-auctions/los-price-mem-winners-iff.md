# Equality follows the fixed priority

When `order` is duplicate-free, `i ∈ order`, and `S`
is nonempty, bidding exactly `losPrice req bid order i S` wins iff `i` precedes every blocker
whose score attains `blockerScore (score req bid) (blockers req bid order i S)` (the maximum of
`0` and the blocker scores).
