# Address where a comparison search stops (specification)

`IsSearchAddress x tree address`
holds when `address` is the address of the node holding `x`, or of the empty slot where a
comparison search for `x` ends. This is a `Prop` specification of comparison search; any
computable function realizing it lives in the proved library.
