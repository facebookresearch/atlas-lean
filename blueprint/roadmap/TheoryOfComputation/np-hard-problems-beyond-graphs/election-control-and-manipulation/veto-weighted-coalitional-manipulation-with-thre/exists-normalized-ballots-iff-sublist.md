# Normalized ballots and the weight split

For a candidate `p < 3`, the manipulators with
weights `ws` can cast linear ballots, none of which vetoes `p`, after which strictly less weight
vetoes `p` than each other candidate exactly when some sublist `s` of `ws` satisfies
`vetoCount S p < vetoCount S (lowOpponent p) + s.sum` and
`vetoCount S p < vetoCount S (highOpponent p) + (ws.sum - s.sum)`. The ballots `S` are
arbitrary; only their veto counts matter.
