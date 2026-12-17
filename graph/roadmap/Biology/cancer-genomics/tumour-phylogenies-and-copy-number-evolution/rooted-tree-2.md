# Rooted tree given by its ancestor relation

`anc u v` says that `u` lies on the path from
the root to `v`, with `anc v v`. The fields make `anc` a partial order (`anc_refl`, `anc_trans`,
`anc_antisymm`) with least element `root` (`root_anc`) in which any two ancestors of a node are
comparable (`anc_total`). A proper ancestor of `v` is an ancestor other than `v`; `u` is the
parent of `v`, and an edge joins them, when `u` is a proper ancestor of `v` and every proper
ancestor of `v` is an ancestor of `u`.
