# Replace Min sift Down

On a `braun` node, `replaceMin` equals `siftDown`: if
   `braun (Node l a r)` then `replaceMin x (Node l a r) = siftDown l x r`.
   The `braun` hypothesis discharges the gap cases of the induction.
