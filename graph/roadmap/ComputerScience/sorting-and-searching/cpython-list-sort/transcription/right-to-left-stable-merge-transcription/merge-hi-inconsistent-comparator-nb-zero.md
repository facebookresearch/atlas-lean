# Merge Hi inconsistent Comparator nb Zero succeed regression

On one fixed cursor geometry, the non-irreflexive comparator gives
`gallop_left.index = 0`, so `bCount = nb - index` consumes all of B and reaches
the `nb = 0` success dispatch.  The strict control gives `index = nb` and a
different successful terminal path.
