# Lower Count

The **lower lineage count** `u_b(h)`: the number of lineages of the history `h` entering the
branch `b` from below. A coalescence on a branch strictly below `b` (`loc ⊂ b`) contributes one
lineage; otherwise its two subtrees contribute theirs. A sampled lineage reached this way has not
coalesced below `b`, and contributes itself if its species is below `b` (at the bottom of its leaf
branch, for `b` that branch).
