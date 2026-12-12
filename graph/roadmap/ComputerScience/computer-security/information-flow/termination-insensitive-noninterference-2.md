# Characterization by the next output

In a labelled transition system with at most one
outgoing label–successor pair at each configuration, `c` satisfies termination-insensitive
noninterference exactly when, for each fixed initial low memory, two finite runs of `c` with
possibly different initial high memories that both emit a common prefix and one more output
emit the same next value. A run that cannot extend the prefix places no constraint on that value.
See Askarov, Hunt, Sabelfeld and Sands (2008), §2, Proposition 1(4).
