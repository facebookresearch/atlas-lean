# Sjoin L

`joinL` for stored black heights (`StronglyJoinableRBT.joinL`): descend
the left spine of `r` while `sbh r > sbh l`, rebalancing with `sbaliL`
at black nodes and `sR` at red nodes.
