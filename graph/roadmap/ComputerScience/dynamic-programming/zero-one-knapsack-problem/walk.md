# Walking back through the table

From row $k + 1$ and profit $p$: if
$A(k + 1, p) = A(k, p)$ skip item $k$, otherwise select index $k$ and continue at profit
$p - p_k$. Returns the selected indices and the sum of their true values.
