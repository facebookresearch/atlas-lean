# Mset del Min

In root form: if `t = Node l a r` is `braun`, then
   `msetTree (delMin t) = msetTree t - {a}`: exactly one occurrence of
   the root is removed. The root form (quantified over `l`, `a`, `r` with
   `t = Node l a r`) lets `mset_delMin_root?` identify the removed
   element with `SplayTree.root? t`.
