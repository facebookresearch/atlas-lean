# Successor of an event

The population vector after an event at population `n`: a
division of a type-`x` cell adds one type-`x` cell, a death of a type-`x` cell removes one
(truncated subtraction, so a type with no cell keeps `0`), and a type-`x` cell producing a
type-`y` cell adds one type-`y` cell and keeps the type-`x` cell.

## Sources

- M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General framework (`(x) → (x), (x)`, `(x) → ∅`, `(x) → (x), (y)`).
