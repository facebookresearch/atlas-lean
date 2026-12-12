# Del Left spec

Combined specification of `delLeft`: when `delLeft t = some (x, t')`,
   `msetTree t = {x} + msetTree t'`, `numNodes t = numNodes t' + 1`,
   `CartesianTree.HeapOrdered t → CartesianTree.HeapOrdered t'`, and
   `braun t → braun t'`. The corresponding
   corollaries below are its projections; the height law is proved
   separately without an order.
