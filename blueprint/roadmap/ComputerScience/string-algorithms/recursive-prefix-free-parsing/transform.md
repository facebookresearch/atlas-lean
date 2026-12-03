# Transform

On an ordered alphabet, emit symbols at the padded predecessor indices of the real rows
sorted by the supplied two-level keys. At positive width, label `j = 0` emits the last leading
bottom; each label `0 < j ≤ |t|` emits letter `j-1`, including the last letter for `j = |t|`.
