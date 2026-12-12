# Cut Forest

An ordered forest at a finite sequence of cuts. `cons children rest` is one root
with its forest of children at the next cut, followed by its siblings. `cons nil nil` is
one tip. The order records sibling enumeration; this datatype carries no probability law.
