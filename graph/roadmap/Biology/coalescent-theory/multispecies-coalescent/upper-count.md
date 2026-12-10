# Upper Count

The **upper lineage count** `v_b(h)`: the number of lineages of the history `h` at the top of
the branch `b`. A node sitting on `b` or below it (`loc ⊆ b`) contributes one lineage, the
ancestor of its subtree; otherwise its two subtrees contribute theirs. A sampled lineage reached
this way has not coalesced below the top of `b`, and contributes itself if its species is
below `b`.
