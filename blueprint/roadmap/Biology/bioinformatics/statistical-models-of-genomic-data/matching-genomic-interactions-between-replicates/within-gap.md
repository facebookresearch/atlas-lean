# Within Gap

Two anchors are **within gap `g`** of each other when they lie on the same chromosome and their
gap `max a.start b.start - min a.stop b.stop - 1` is at most `g`. For disjoint anchors the gap is
the number of base-pair positions strictly between them, `0` for adjacent anchors; for overlapping
anchors it is negative. So `g = -1` says that the anchors overlap, sharing a position, `g = 0` also
admits adjacent anchors, and for `g ≥ -1` this is IDR2D's maximal gap between anchors.
