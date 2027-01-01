# Adjacent Transition

The corrected adjacent transition is an equality of actual regular sections.
No field uses the adjacency hypothesis `_next : j.val = i.val + 1`: the structure makes sense for
any two chart indices. It is retained only to keep the call shape `AdjacentTransition B i j h` of
its callers (`StandardSystem.overlap` and the wanted `nativeAdjacentDegenerationTransition`), where
the adjacency of the two charts is supplied.
