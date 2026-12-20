# Get Min

The `Option`-valued root label of a heap, defined by
`getMin .empty = none` and `getMin (.hp x hs) = some x` for every
`hs`. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `get_min`; the `none` case is the
totalization here.)
