# Epoch

For $0\le e\lt n-2$, the finite epoch is the pair $(P_{e+1},a_{e+1}-a_e)$:
`blocksAfter S.history (e + 1)` gives the populations and `S.age (e + 1) - S.age e` the
positive elapsed time, with ages in increasing order. Neither terminal edges before $a_0$ nor
the unbounded root population are finite epochs.
