# Eliminate

Eliminate the block `cutoff` blocks out, using `args` in slot order. Inner references
are unchanged, a missing slot of the eliminated block becomes the dummy constant, and
references further out lose one level. The arguments must be closed for this operation to be
capture-avoiding; `HeadStep` enforces that premise.
