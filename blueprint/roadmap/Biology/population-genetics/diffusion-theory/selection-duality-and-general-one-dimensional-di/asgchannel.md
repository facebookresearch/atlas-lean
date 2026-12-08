# ASGChannel

**Event kinds of the ancestral selection graph.**
A backward event kind in the ancestral selection graph: branching of a line into its
incoming and continuing branches, coalescence of two lines into their common parent line,
a mutation mark of destination type `0` or `1` placed on a line, or an idle filler event
emitted after the graph freezes. Lines are addressed by persistent labels; events addressing
absent labels are stale and change nothing. Coalescence channels are unordered pairs: the
canonical representative has `line₁ < line₂`.
