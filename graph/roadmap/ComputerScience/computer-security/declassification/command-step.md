# Command Step

One small step of a command: `CommandStep Γ c M α c' M'` says that `c` in memory `M`
steps to `c'` in memory `M'` with the optional low event `α`. A step that performs an ordinary
or declassifying assignment to a low variable, possibly in the first part of a sequence, emits
the updated low projection; every other step is silent.
Command steps exclude whole-program termination. Guards use nonzero as true.
High-target declassification is interpreted as a silent store update.
