# Generic optimal disclosure pools baits with switches

In [disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md), call the problem *generic* if no three prospects have collinear payoffs and $\pi_i \ne \pi_j$ and $v_i \ne v_j$ for all distinct $i, j \in P$. Prospect $i$ is *to the NW* of prospect $j$ if $\pi_i \le \pi_j$ and $v_i \ge v_j$. Let the problem be generic and $\langle \sigma, S \rangle$ a profit-maximizing disclosure rule. Then $P$ is the disjoint union of three sets, the *bait* prospects $V$, the *switch* prospects $\Pi$ and the *isolated* prospects $I$, such that

1. the pool of every signal sent with positive probability is either $\{i\}$ with $i \in I$ or $\{i, j\}$ with $i \in V$, $j \in \Pi$ and $i$ to the NW of $j$;
2. every bait and every switch prospect is pooled with another prospect with probability one, that is $\sigma_s(i) > 0$ only for signals $s$ whose pool has two prospects, and every isolated prospect is never pooled.

## Proof sketch

By [the collinearity of pooled prospects](pooled-prospects-lie-on-a-line-without-strict-order.md) and genericity, every pool has at most two prospects, and a pool $\{i, j\}$ consists of two prospects that are not strictly ordered, so one is strictly to the NW of the other. A prospect cannot be pooled both with a prospect to its SE and with one to its NW: the two signals would have strictly unordered posterior payoffs, by genericity, contradicting [the ordering of signals](profit-maximizing-disclosure-sends-ordered-signals.md). So put $i$ in $V$ if all its partners are to its SE, in $\Pi$ if all are to its NW, and in $I$ if it has none. A pooled prospect $i$ with partner $j$ cannot also be revealed alone with positive probability, since the posterior payoffs of $\{i\}$ and $\{i, j\}$ would be strictly unordered.

## Depends on

- [Disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md)

## Proof depends on

- [Prospects pooled by a profit-maximizing rule lie on a line and are not strictly ordered](pooled-prospects-lie-on-a-line-without-strict-order.md)
- [Profit-maximizing disclosure sends ordered signals](profit-maximizing-disclosure-sends-ordered-signals.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section IV, Definitions 4 and 5 and Proposition 1 with its proof. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
