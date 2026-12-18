# Mset del Min2

Second deletion: `delMin2` removes the root, in `Node` form: if `Node l a r` is `braun` then
   `msetTree (delMin2 (Node l a r)) = msetTree (Node l a r) - {a}`.
