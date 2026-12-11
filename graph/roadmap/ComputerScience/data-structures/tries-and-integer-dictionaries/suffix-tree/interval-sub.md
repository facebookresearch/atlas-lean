# Interval Sub

For a list `T` and positions `l` and `r`, the inclusive interval substring $T[l..r]$, that is
$\mathrm{extract}\ T\ l\ (r + 1)$: empty when $r + 1 \le l$ or $\mathrm{length}\ T \le l$, and cut
off at the end of `T` when $\mathrm{length}\ T \le r$.
