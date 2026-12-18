# Coal Vector

Entry `i : Fin (n − 1)` is `firstCoalMean η (i.val + 2)`, in increasing lineage-count
order. This integrates `exp(−choose(i+2,2) * cumRate η t)` over positive times. With a valid
coalescent clock and integrable survival it is a finite mean; the formula itself is total.
