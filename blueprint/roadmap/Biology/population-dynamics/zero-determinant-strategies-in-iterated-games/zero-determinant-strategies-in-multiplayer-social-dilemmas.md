# Zero-determinant strategies in multiplayer social dilemmas

**Multiplayer dilemma.** A group of $n \ge 2$ players repeatedly chooses to cooperate (C) or defect (D). In a round where $j$ of the other $n - 1$ players cooperate, a cooperator receives $a_j$ and a defector $b_j$, $j = 0, \dots, n-1$. The game is a social dilemma if (a) $a_{j+1} \ge a_j$ and $b_{j+1} \ge b_j$, (b) $b_{j+1} > a_j$, and (c) $a_{n-1} > b_0$. In the linear public goods game with contribution $c > 0$ and multiplication factor $1 < r < n$, $a_j = rc(j+1)/n - c$ and $b_j = rcj/n$.

**Memory-one strategies.** In the infinitely repeated game, a memory-one strategy is a vector $\mathbf p = (p_{C,n-1}, \dots, p_{C,0};\, p_{D,n-1}, \dots, p_{D,0})$, where $p_{S,j}$ is the probability of cooperating after a round in which the player used $S$ and $j$ co-players cooperated.

**Definition and theorem.** $\mathbf p$ is a *zero-determinant (ZD) strategy* if there are constants $l$, $s$ and $\phi \ne 0$ with

$$p_{C,j} = 1 + \phi\Big[(1-s)(l - a_j) - \frac{n-j-1}{n-1}\,(b_{j+1} - a_j)\Big], \qquad p_{D,j} = \phi\Big[(1-s)(l - b_j) + \frac{j}{n-1}\,(b_j - a_{j-1})\Big]$$

for all $j$. A player $i$ using such a strategy enforces, against any strategies of the co-players, the linear relation

$$\pi_{-i} = s\,\pi_i + (1-s)\,l$$

between her long-run payoff $\pi_i$ and the average payoff $\pi_{-i} = \frac{1}{n-1}\sum_{j\ne i}\pi_j$ of her co-players. The *slope* $s$ sets how co-players' payoffs track hers. The *baseline* $l$ is, for $s \ne 1$, the payoff at which the line $\pi_{-i} = s\,\pi_i + (1-s)\,l$ meets the diagonal $\pi_{-i} = \pi_i$; for $s = 1$ the relation reads $\pi_{-i} = \pi_i$ and $l$ does not enter the definition. If every player uses a ZD strategy with the same baseline $l$ and slope $s$, where $s \ne 1$ and $s \ne -1/(n-1)$, every player's long-run payoff is $l$. The relation does not involve $\phi$, whose magnitude sets how fast payoffs converge to it. In the public goods game:

- proportional Tit-for-Tat, $p_{C,j} = p_{D,j} = j/(n-1)$, is the ZD strategy with $s = 1$, $\phi = 1/c$, and enforces the fair relation $\pi_{-i} = \pi_i$;
- *extortionate* strategies have $l = 0$ and $0 < s < 1$, guaranteeing $\pi_i \ge \pi_{-i}$;
- *generous* strategies have $l = rc - c$ and $0 < s < 1$, guaranteeing $\pi_i \le \pi_{-i}$;
- ALLD and ALLC are ZD strategies with $s = \frac{(n-1)r - n}{(n-1)r}$, $\phi = \frac{(n-1)r}{cn(r-1)}$ and baselines $l = 0$ and $l = rc - c$ respectively.

## Remarks

Hilbe, Wu, Traulsen and Nowak call $l$ the baseline payoff because "when all players adopt the same ZD strategy, then $\pi_i=\pi_{-i}$, and Eq. (2) implies that each player obtains the payoff $\pi_i=l$" (J. Theor. Biol., Section 2.2; likewise Proc. Natl. Acad. Sci. USA, after Eq. 5). The setting of the statement is theirs or presupposed by their formulas: $l$ is the intersection with the diagonal "when $s\neq 1$" (J. Theor. Biol., legend of Fig. 1), for $s = 1$ "the parameter $l$ in the definition of ZD strategies becomes irrelevant" (Proc. Natl. Acad. Sci. USA, before Eq. 6), and the payoffs of a group of ZD strategists with parameters $l_k$ and $s_k$ are $\pi_k = (1+\kappa_k)\sum_m \kappa_m l_m / \sum_m \kappa_m - \kappa_k l_k$ with $\kappa_k = (n-1)(1-s_k)/(1+(n-1)s_k)$ (defined when $1 + (n-1)s_k \ne 0$ and $\sum_m \kappa_m \ne 0$, which for a common $s$ are $s \ne -1/(n-1)$ and $s \ne 1$) (J. Theor. Biol., Eqs. (3)–(4) and Appendix A.2), which is $l$ for every player when all share $l$ and $s$. For $s = 1$ their Table 2 gives proportional Tit-for-Tat the baseline $(rc - c)/2$, the payoff of a group of proportional Tit-for-Tat players when payoffs are defined as the limit for vanishing implementation errors (Appendix A.1, Eq. (12)).

Without these conditions the baseline sentence fails. For $s = 1$ the sources say so: $l$ "becomes irrelevant" (Proc. Natl. Acad. Sci. USA, before Eq. 6), and when "all players apply the strategy pTFT", "the payoffs critically depend on the players' cooperation probabilities in the initial round" (J. Theor. Biol., Appendix A.1). Derived, not stated in the sources: in the public goods game proportional Tit-for-Tat is a ZD strategy with $s = 1$ for every baseline, and a group of proportional Tit-for-Tat players that starts by cooperating keeps cooperating and earns $rc - c$, while one that starts by defecting earns $0$; and for $s = -1/(n-1)$, with different first moves: for $n = 2$, anti-Tit-for-Tat ($p_{C,1} = p_{D,1} = 0$, $p_{C,0} = p_{D,0} = 1$) is the ZD strategy with $s = -1$, $l = (r-1)c/2$ and $\phi = 1/((r-1)c)$; two anti-Tit-for-Tat players who start with $(C, D)$ repeat $(C, D)$ and earn $a_0 = rc/2 - c$ and $b_1 = rc/2$, while from $(C, C)$ they alternate between $(C, C)$ and $(D, D)$ and both earn $l$.

Derived, not stated in the sources: the mean payoffs over the first $N$ rounds satisfy the relation up to $1/(|\phi| N)$. By Akin's lemma, $(\mathbf p - \mathbf p^{\mathrm{Rep}}) \cdot \bar v(N) = (q_C(N+1) - q_C(1))/N$, of absolute value at most $1/N$, for the mean $\bar v(N)$ of the outcome distributions of the first $N$ rounds (Proc. Natl. Acad. Sci. USA, Eq. 1), and the left side is $\phi\,\big((1-s)\,l + s\,\pi_i(N) - \pi_{-i}(N)\big)$ by Eq. 4 there.

The sources take $1 < r < n$ in the public goods game (J. Theor. Biol., Table 1; Proc. Natl. Acad. Sci. USA, introduction). Derived, not stated in the sources: the public goods clauses above use only $c > 0$ and $r > 1$.

## Proof sketch

For $n = 2$ this is the Press–Dyson construction: the vector $\tilde{\mathbf p}$ obtained by subtracting the player's own "repeat" indicator from $\mathbf p$ is a linear combination of the payoff vectors and the all-ones vector, and any stationary distribution $v$ of the joint Markov chain satisfies $v\cdot\tilde{\mathbf p} = 0$, which reads as a linear payoff relation. With $n$ players the joint chain has $2^n$ states, but the same argument goes through with the co-players' average payoff in place of the single opponent's (J. Theor. Biol. 2015, Eqs. (1)–(2), which builds on the multiplayer construction of Hilbe, Wu, Traulsen and Nowak, PNAS 2014). Feasibility requires all $p_{S,j} \in [0,1]$, which restricts $(l, s, \phi)$. When every player uses a ZD strategy with parameters $l_k, s_k$, and $1 + (n-1)s_k \ne 0$ for each $k$ and $\sum_m \kappa_m \ne 0$, the $n$ enforced relations determine the payoffs (J. Theor. Biol. 2015, Eqs. (3)–(4)); with a common baseline $l$ and slope $s \ne 1, -1/(n-1)$ their unique solution gives every player $l$.

## Sources

- C. Hilbe, B. Wu, A. Traulsen, M. A. Nowak, "Evolutionary performance of zero-determinant strategies in multiplayer games", Journal of Theoretical Biology 374 (2015), 115–124, Sections 2.1–2.2 (Eqs. (1)–(4), Tables 1–2, Fig. 1) and Appendix A.1–A.2, <https://doi.org/10.1016/j.jtbi.2015.03.032> (PMC4425415).
- C. Hilbe, B. Wu, A. Traulsen, M. A. Nowak, "Cooperation and control in multiplayer social dilemmas", Proceedings of the National Academy of Sciences USA 111 (2014), 16425–16430, Results ("Memory-One Strategies and Akin's Lemma", Eq. 1; "Zero-Determinant Strategies in Multiplayer Social Dilemmas", Eqs. 2–6; "Important Examples of ZD Strategies", Eq. 7), <https://doi.org/10.1073/pnas.1407887111>.
