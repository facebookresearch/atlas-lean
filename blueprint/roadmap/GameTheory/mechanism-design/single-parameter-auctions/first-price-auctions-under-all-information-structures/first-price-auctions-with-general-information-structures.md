# First-price auctions with general information structures

A single good is sold by a first-price auction to bidders $i \in \{1, \dots, N\}$, $N \ge 2$, whose values lie in a compact interval $V = [\underline v, \bar v] \subseteq [0, \infty)$ and are jointly distributed according to a Borel probability measure $\mu$ on $V^N$. The prior is *symmetric* if $\mu(\xi(X)) = \mu(X)$ for every permutation $\xi$ of the bidders' identities and every measurable $X \subseteq V^N$. It is assumed that for every $x \in \mathbb{R}$ the event that the $N - 1$ lowest values sum to $x$ has probability zero. Bidders are risk neutral with quasilinear utility.

Each bidder submits a bid in $B = [0, \bar v]$; the high bidders $W(b) = \{i : b_i \ge b_j \text{ for all } j\}$ win with equal probability, $q_i(b) = \mathbf 1_{i \in W(b)}/|W(b)|$, and the winner pays his bid. An *information structure* $\mathcal S = ((S_i)_{i}, \pi)$ consists of measurable spaces $S_i$ of signals and a measurable map $\pi$ from $V^N$ to probability measures on $S = \prod_i S_i$. A strategy of bidder $i$ is a measurable map $\sigma_i$ from $S_i$ to probability measures on $B$, and bidder $i$'s surplus is

$$
U_i(\mathcal S, \sigma) = \int_{V^N} \int_S \int_{B^N} (v_i - b_i)\,q_i(b)\,\sigma(db \mid s)\,\pi(ds \mid v)\,\mu(dv).
$$

An *equilibrium* is a Bayes Nash equilibrium in which no bidder bids, with positive probability, in a set of bids where he is sure his bid exceeds his value: if $\Pr(b_i \in X) > 0$ then $\Pr(b_i \in X, b_i \le v_i) > 0$. The *winning-bid distribution* is

$$
H(b; \mathcal S, \sigma) = \int_{V^N}\int_S \sigma([0, b]^N \mid s)\,\pi(ds \mid v)\,\mu(dv),
$$

revenue is $R(\mathcal S, \sigma) = \int_B b\,H(db; \mathcal S, \sigma)$, bidder surplus is $U(\mathcal S, \sigma) = \sum_i U_i(\mathcal S, \sigma)$, the efficient surplus is $T = \int_{V^N} \max\{v\}\,\mu(dv)$, and an equilibrium is *efficient* if its total surplus equals $T$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Dirk Bergemann, Benjamin Brooks and Stephen Morris, "First-Price Auctions with General Information Structures: Implications for Bidding and Revenue", Econometrica 85(1) (2017), 107–143, doi:10.3982/ECTA13958, Section 2 (pp. 109–111) and the definitions of symmetry and of the winning-bid distribution in Section 4 (pp. 117 and 120).
