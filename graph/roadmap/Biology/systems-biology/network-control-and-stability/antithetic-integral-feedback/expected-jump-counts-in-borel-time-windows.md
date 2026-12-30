# Expected jump counts in Borel time windows

On a countable discrete state space take a jump–hold realization with arbitrary initial law and nonnegative off-diagonal rates $q(x,y)$ of finite row sums. Write $Y_n$ for the jump chain, $T_n$ for the arrival times starting at $T_0=0$, and $B$ for a set of ordered pairs of distinct states. Put $q_B(x)=\sum_{y:(x,y)\in B}q(x,y)$. Assume $T_n\to\infty$ almost surely and let $X_s=Y_n$ on $T_n\le s<T_{n+1}$. For any deterministic Borel set $J\subseteq[0,\infty)$ let $N_B(J)$ count the indices $n\ge0$ with $T_{n+1}\in J$ and $(Y_n,Y_{n+1})\in B$. Then in $[0,\infty]$,

$$
\mathbb E N_B(J)=\mathbb E\int_J q_B(X_s)\,ds=\int_J\mathbb E[q_B(X_s)]\,ds.
$$

In particular $J=(0,t]$ counts jumps through time $t$, including a jump at $t$. No bound on the expected total number of jumps is required.

## Depends on

- [Is Jump Hold](is-jump-hold.md)
- [Jump Time](jump-time.md)
- [State At](state-at.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Total rate](total-rate.md)

## Proof depends on

- [One holding interval with a time window](one-holding-interval-with-a-time-window.md)
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Sum the one-interval identities using nonnegative partial sums. Identify the unique active holding interval at each time on a single event of probability one.

## Sources

Derived here. For a fixed cutoff and nonnegative transition rewards see the private lemma `paidBalance` in `library/Domains/Biology/Biophysics/AntitheticIntegralFeedback.lean`. The time window here need not be an initial interval.
