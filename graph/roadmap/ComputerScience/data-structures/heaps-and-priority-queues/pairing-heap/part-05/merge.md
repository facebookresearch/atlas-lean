# Merge

Direct merge for a linearly ordered `α`, defined by
`merge .empty h = h`, `merge h .empty = h`, and
`merge (.hp x hsx) (.hp y hsy) = if x < y then .hp x (.hp y hsy :: hsx)
else .hp y (.hp x hsx :: hsy)`. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `merge`.)
