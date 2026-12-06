# Semantics

Exact operational semantics, retaining action labels and the deadlock computation convention.
The outer label `none` denotes send, receive or loss; `some none` denotes `τ`, and
`some (some a)` denotes the visible action `a`.
