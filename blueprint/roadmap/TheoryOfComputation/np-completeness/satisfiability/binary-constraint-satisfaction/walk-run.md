# The table walk

From `lk e` with $J$ holding the binary encoding of $j$, $A$ the table of
$\mathit{as}$, $T$ the reversed table of $\mathit{pre}$, and the value register of $e$, $D$,
$S_3$, $S_4$ empty, the machine reaches, within
$(|\mathit{as}| + 1)(2|\mathrm{enc}(j)| + 3|\mathrm{tbl}(\mathit{pre} \mathbin{+\!\!+}
\mathit{as})| + 8)$ steps, `tblRs e` if $j < |\mathit{as}|$ and `no` otherwise; in the first case
$A$ holds the table of the entries after $j$, $T$ the reversed table of $\mathit{pre}$ and the
entries up to $j$, the register holds the contents of entry $j$, $J$, $D$, $S_3$, $S_4$ are
empty, and every other stack except the sink is kept.
