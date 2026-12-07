# Abstract DPLL trail

A sequence of literals `(variable, polarity)` with a decision bit
for each entry. Raw trails allow repeated entries for a variable if every occurrence has the
same polarity. In contrast, `Trail.push` requires a variable not yet present.
