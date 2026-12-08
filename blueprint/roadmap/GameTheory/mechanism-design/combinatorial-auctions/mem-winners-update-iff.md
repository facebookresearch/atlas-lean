# Characterization of winning

When `order` is duplicate-free and `i ∈ order`, against
fixed other reports bidder `i` wins with report `(S, b)` iff its score `b / √|S|` beats every
blocker of `S` in `winners req bid (order.erase i)` (strictly higher score, or equal score with
`Precedes order i j`).
