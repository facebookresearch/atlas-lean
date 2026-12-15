# H-well-foundedness

A binary relation `R` is H-well-founded if one-step extension is
inductively well-founded on the finite `R`-homogeneous lists. A list is homogeneous when
`R` relates each later entry to each earlier entry, so the empty list and all singleton lists
are included. A child is smaller than its parent exactly when it is the parent with one entry
appended. See Berardi, Oliva, and Steila, *Proving termination of programs having transition
invariants of height ω*, §3, p. 238.
