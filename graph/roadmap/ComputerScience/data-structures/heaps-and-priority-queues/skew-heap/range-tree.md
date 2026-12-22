# Range Tree

A recursively defined tree over `ℕ`: `rangeTree m 0 = .leaf` and
`rangeTree m (k + 1) = insert m (rangeTree (m + 1) k)`. For positive
`k`, this inserts `m + k - 1`, then the preceding values down to `m`,
in that temporal order.
