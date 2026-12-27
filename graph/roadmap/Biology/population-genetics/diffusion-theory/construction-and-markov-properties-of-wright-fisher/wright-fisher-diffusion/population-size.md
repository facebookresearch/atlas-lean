# Population Size

With costs $\theta\in(0,1)$ and $1$, keep the first draw reaching or exceeding $R$
when `keep` is true. Otherwise discard it only on a strict overshoot. The size is zero
for nonpositive budgets or if the first draw exceeds the budget and is discarded.
