# Closest Count

The number of closest reference leaves in a ranked history, with leaf zero the target.
Until that leaf first participates, it stays at index zero. For a reference-reference
merger the new lineage keeps the lower index, exactly as in `Coalescent.mergeBlocks`;
we need only add the two descendant counts. The empty panel returns zero.
