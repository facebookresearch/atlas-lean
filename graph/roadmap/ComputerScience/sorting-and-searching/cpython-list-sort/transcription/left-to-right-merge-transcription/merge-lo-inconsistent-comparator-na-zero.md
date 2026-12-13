# Merge Lo inconsistent Comparator na Zero succeed regression

On one fixed machine geometry, the non-irreflexive comparator gives
`gallop_right.index = na` and reaches the `na = 0` success hedge, whereas the
strict control gives index zero and a different successful terminal path.
