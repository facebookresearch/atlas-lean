# TreeSwap path mixture lemma, expected form

Let $K$ be a finite nonempty set of actions and
$F$ a set of loss vectors $K\to[0,1]$ closed under convex combinations. Let $A$ be a learner, which
recommends a distribution $A(\xi,h)$ on $K$ from a seed $\xi$ and a history $h$ of losses, and which
is an external-regret learner as TreeSwap's construction takes it: measurable in its seed and
history, with expected external regret at most $R(n)$ after $n$ rounds against every measurable
adaptive adversary with losses in $F$, for seeds drawn from a law $\mu$. Suppose that for every seed
$\xi$ and every sequence of $M$ losses $\ell_1,\ldots,\ell_M$ in $F$, the external regret of $A$ on
it, $\sum_j\sum_a q_j(a)\ell_j(a)-\min_{a\in K}\sum_j\ell_j(a)$ with
$q_j=A(\xi,(\ell_1,\ldots,\ell_{j-1}))$, is at most $\varepsilon M$. Let $M\ge2$, $d\ge1$ and
$M^{d-1}\le T\le M^d$. Then for every law of the bank of seeds for the instances of $A$, TreeSwap
has expected normalized swap regret at most $\varepsilon+3/d$ after $T$ rounds: $T\ge1$, TreeSwap's
learner is measurable in the bank of seeds and the history, and for every adaptive adversary that
chooses the loss of each round in $F$, measurably in its own seed, the history of play and losses
and the current distribution, with its seed drawn from any law and independently of the bank of
seeds, the swap regret
$\sum_t\sum_a p_t(a)\ell_t(a)-\min_{\phi:K\to K}\sum_t\sum_a p_t(a)\ell_t(\phi(a))$ of the
distributions $p_t$ that TreeSwap plays and the losses $\ell_t$ over the $T$ rounds, divided by $T$,
is integrable with expectation at most $\varepsilon+3/d$.

## Sources

- derived here, from the bound of Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich, *From external to swap regret 2.0: an efficient reduction for large action spaces*, STOC 2024; the full version, arXiv:2310.19786v4 (the version read): Section 3, Theorem 3.1, which holds for every sequence of losses.
