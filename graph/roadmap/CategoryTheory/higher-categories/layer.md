# Interchange audit — diagnostic trace equivalence for bicategory coherence

A generator layer: head symbol, left-whisker depth, right-whisker extent.

`leftDepth` and `rightDepth` count `whiskerLeft` / `whiskerRight` wrappings.
They are depth-level census values, rather than typed strand intervals. The
head symbol also omits constant arguments and truncates free-variable hashes,
so census equality does not identify the original generator expressions.
