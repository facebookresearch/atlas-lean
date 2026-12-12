# Tbrauns

`Tbrauns k xs`: running time of `brauns k xs` (book §11.5.3.2). The
trailing `+ 1` is the cost of the dispatch itself. The recursive result
is bound once (as in `brauns`), so the recurrence counts a single
recursive call per level.
