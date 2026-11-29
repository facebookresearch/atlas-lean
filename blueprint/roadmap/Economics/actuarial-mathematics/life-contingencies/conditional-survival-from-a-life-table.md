# Conditional survival probabilities from a life table

Let $n \ge 0$ and let $l_0 \ge l_1 \ge \dots \ge l_n \ge 0$ be a finite life table of real numbers with $l_0 > 0$. Take the law on $n + 1$ outcomes that gives, for each $k < n$, the death outcome in $(k, k+1]$, dated $k + 1$, mass $(l_k - l_{k+1})/l_0$, and the residual survivor outcome, dated $n + 1$ as a marker of survival past date $n$, mass $l_n/l_0$. Let $T$ be the date of the outcome, so that strict survival past an age $t \le n$ is the event $\{T > t\}$. Then for natural numbers $x$ and $k$ with $x + k \le n$ and $l_x > 0$, $P(T > x + k \mid T > x) = l_{x+k}/l_x$. The table makes no claim about survival beyond date $n$.

## Sources

- The statement is derived on this page from its definitions and the linked results; no external source is followed.
