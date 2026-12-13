# Grow Graph

Grow an AIG from a line of age `age` for remaining time `t`, stopping at depth `depth`.
Fresh clocks are indexed by binary branch addresses. Head ages continue through a split;
tail ages restart at zero. A line without a split ends at selective age `age + t`.
