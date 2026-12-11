# Adds spec gen

For a Braun tree `t`, when `adds xs n t` is started at
`n = numNodes t`, its list is `list t ++ xs`, it is Braun, and it has
`numNodes t + xs.length` nodes. The induction maintains `n = |t|` at
each step (via `size_add_hi`): the tree grows by one, and so does the
index.
