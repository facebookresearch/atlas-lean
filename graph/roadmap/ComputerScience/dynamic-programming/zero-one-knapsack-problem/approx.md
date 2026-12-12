# Knapsack FPTAS

Load the items and compute the largest fitting value $M$. If $M = 0$,
return the empty set, a constant output (the empty list and the value $0$). Otherwise compute
$c = n b$ and $d = a M$, write the rounded profits into an array, and return the list emitted by
the profit-indexed program `ProfitDP.solveCore` on those profits, with its true value.
