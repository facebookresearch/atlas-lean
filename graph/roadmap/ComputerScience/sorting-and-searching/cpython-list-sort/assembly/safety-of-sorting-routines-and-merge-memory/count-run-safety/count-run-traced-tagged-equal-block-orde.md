# Count Run Traced tagged equal block order regression

A tagged equal block is reversed locally before the whole descending
prefix.  The exact trace pins the local keys phase, local synchronized-values
phase, whole keys phase, and whole synchronized-values phase in that order;
the final equal keys retain payload order `20,21`.
