# Swap regret of the path mixture is controlled by external regret of the levels

Let $K$ be a finite nonempty set of actions and
$F$ a set of loss vectors $K\to[0,1]$ closed under convex combinations. Let $A$ be a learner, which
recommends a distribution $A(\xi,h)$ on $K$ from a seed $\xi$ and a history $h$ of losses, and which
is an external-regret learner as TreeSwap's construction takes it: measurable in its seed and
history, with expected external regret at most $R(n)$ after $n$ rounds against every measurable
adaptive adversary with losses in $F$, for seeds drawn from a law $\mu$. Suppose that for every seed
$\xi$ and every sequence of $M$ losses $\ell_1,\ldots,\ell_M$ in $F$, the external regret of $A$ on
it, $\sum_j\sum_a q_j(a)\ell_j(a)-\min_{a\in K}\sum_j\ell_j(a)$ with
$q_j=A(\xi,(\ell_1,\ldots,\ell_{j-1}))$, is at most $\varepsilon M$. Let $M\ge2$, $d\ge1$ and
$M^{d-1}\le T\le M^d$. Then for every bank of seeds for the instances of $A$ and every sequence of
losses $\ell_1,\ldots,\ell_T$ in $F$, the distributions $p_1,\ldots,p_T$ that TreeSwap plays on it,
$p_t$ after the losses of the rounds before $t$, have swap regret
$\sum_t\sum_a p_t(a)\ell_t(a)-\min_{\phi:K\to K}\sum_t\sum_a p_t(a)\ell_t(\phi(a))$ at most
$T(\varepsilon+3/d)$.

Source's version: Dagan, Daskalakis, Fishelson and Golowich state this for a countable set of
actions and a class of utilities in $[0,1]$ closed under convex combinations, for a learner that
plays distributions and whose normalized external regret over $M$ rounds is at most $\varepsilon$
for every sequence of utilities an adaptive adversary chooses; here the set of actions is finite,
losses replace utilities, and the learner has a seed, with the bound for every seed, and, as
TreeSwap's construction takes it, the learner is measurable with an expected-regret guarantee, which
the source does not assume.

## Remarks

The source's claims beyond the statement above. Dagan, Daskalakis, Fishelson and Golowich work with a countable set
$\mathcal X$ of actions, with the discrete σ-algebra (Section 2.1, p. 10 of the full version, whose printed pages are used
here), and a class $\mathcal F \subseteq [0,1]^{\mathcal X}$
of utilities closed under convex combinations. They assume that for every horizon some learner keeps its normalized
external regret against an adaptive adversary at most $R_{\mathrm{Alg}}(T)$ over $T$ rounds (Assumption 1, p. 12). For
$M \ge 2$ and $M^{d-1} \le T \le M^d$, the distributions that TreeSwap plays then have normalized swap regret at most
$R_{\mathrm{Alg}}(M) + 3/d$ against every sequence of utilities the adversary picks (Theorem 3.1, p. 12). They stress that
the reduction does not depend on the number of actions, and apply it to infinite function classes (Section 3, p. 12,
and Section 3.2, p. 16). Their swap regret is the distributional one, for a learner that plays a distribution over
actions; they recall that a learner which must play a single action, possibly at random, faces a lower bound of order
$\sqrt{NT}$ with $N$ actions, which the distributional setting escapes (Section 2.1, p. 10). The bound in expectation
against adaptive adversaries is the [expected form of the lemma](tree-swap-has-expected-swap-regret.md).

## Sources

- Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich, *From external to swap regret 2.0: an efficient reduction for large action spaces*, STOC 2024, Theorem 1.1 (for $T=M^d$) and Algorithm 1; the full version, arXiv:2310.19786v4 (the version read): Section 3, Assumption 1, Algorithm 1 and Theorem 3.1 with its proof.
