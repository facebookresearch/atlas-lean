# Pair Check

Head check of a pair of nodes: `none` when the observations at the two heads differ,
else the successor pairs still to check: the continuations of a common action, or the
labelled continuation pairs of a common choice (label sets compared as sets, one first-match
pair per branch entry of the first node). Completion and the head observation of a choice are
self-loops covered by the current pair and give no pair (`some []`), as do two nodes without
a head.
