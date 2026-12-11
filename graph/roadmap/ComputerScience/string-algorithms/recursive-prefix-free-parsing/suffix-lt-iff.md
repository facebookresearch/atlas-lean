# Suffix lt iff

For a positive width, a deterministic word trigger (with the bottom window forced) and a
linearly ordered text, two suffix starts compare first by their actual proper phrase suffixes
and, only on equality, by the suffixes of the rank parse starting *after* the owning phrases.
This includes the empty text suffix; indices past the text denote that same empty suffix.
