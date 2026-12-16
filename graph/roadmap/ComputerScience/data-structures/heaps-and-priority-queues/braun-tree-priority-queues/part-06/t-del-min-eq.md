# T del Min eq

The defining equation of `T_delMin` on a node whose left child is
   non-empty: `T_delMin (Node l x r) = T_delLeft l + (match delLeft l
   with some (y, l') => T_siftDown r y l' | none => 0)` when
   `l ≠ Leaf`. (For `l = Leaf`, `T_delMin (Node Leaf x r) = 0` by
   definition.)
