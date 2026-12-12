# End Row

For a finite-state real-weighted HMM with decidable state and symbol equality, observations
$x_0, \dots, x_T$, and state $i$, the END row sums the sweep's final-state entries, without another
transition. A left key $j$ tracks $i \to j$; a right key $\gamma$ tracks emission of $\gamma$ from
$i$. The predecessor sets consist exactly of the nonzero incoming edges. Source: Churbanov and
Winters-Hilt (2008), Methods, termination following Eqs. (4) and (6).
