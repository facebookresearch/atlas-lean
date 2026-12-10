# Step

One step of binary segmentation after the history `H` of locations and directions selected so
far, when a split point is still free: the location `b` that the tie-breaking rule picks among
the split points maximising `|g_{(s,b,e)}ᵀ y|` over the segments `{s, …, e}` of the partition
induced by the locations of `H`, and its direction `sign(g_{(s,b,e)}ᵀ y)`. When no split point is
free, `b` is whatever the rule returns on the empty set; `model` takes no step then.
