# Partner strategies in linked multichannel donation games

Two players interact repeatedly in $m$ donation games played in parallel. In game $k$, cooperation costs $c_k$ and
gives the co-player a benefit $b_k$, with $0 < c_k < b_k$. Strategies of any complexity are
[behaviour strategies](strategy.md); each intended action is flipped with probability $\varepsilon$
([implementation errors](with-errors-2.md)); and a player's payoff is the sum over the games of the
[per-round payoffs](payoff-two.md), averaged over the rounds.

- A strategy is [self-cooperative](is-self-cooperative.md) if, for every game $k$ and every $\eta > 0$, for all small
  enough $\varepsilon > 0$, its average cooperation rate in game $k$ against itself over the first $n$ rounds is at
  least $1 - \eta$ for all large $n$.
- A strategy $\sigma$ is a [Nash equilibrium](is-nash.md) if, for every strategy $\tau$ and every $\eta > 0$, for all
  small enough $\varepsilon > 0$, there is a round $N$ such that for all $n, n' \ge N$ the average payoff of $\tau$
  against $\sigma$ over the first $n$ rounds is at most the average payoff of $\sigma$ against itself over the first
  $n'$ rounds plus $\eta$.
- A strategy is a [partner](is-partner-2.md) if it is a Nash equilibrium and self-cooperative.

A *linked* [reactive strategy](reactive.md) $\mathbf p \in \mathcal R_L$ is given by cooperation probabilities
$p^k_{\mathbf a} \in [0, 1]$ in game $k$ after the co-player's action profile $\mathbf a \in \{C, D\}^m$ in the previous
round, together with any first move. An *unlinked* one $\mathbf q \in \mathcal R_U$ is given by probabilities
$q^k_x \in [0, 1]$ in game $k$ after the co-player's action $x \in \{C, D\}$ in game $k$, and is identified with the
linked strategy $p^k_{\mathbf a} = q^k_{a_k}$ with the same first move. Write $e^k_{\mathbf a} = 1$ if the $k$-th entry
of $\mathbf a$ is $C$ and $e^k_{\mathbf a} = 0$ otherwise.

1. A self-cooperative $\mathbf p \in \mathcal R_L$ is a partner if and only if
   $\displaystyle \sum_{k=1}^{m} c_k\bigl(1 - e^k_{\mathbf a}\bigr) \le \sum_{k=1}^{m} b_k\bigl(1 - p^k_{\mathbf a}\bigr)$
   for every $\mathbf a \in \{C, D\}^m$.
2. A self-cooperative $\mathbf q \in \mathcal R_U$ is a partner if and only if $q^k_D \le 1 - c_k/b_k$ for every game
   $k$.
3. For $m = 2$, a self-cooperative $\mathbf p \in \mathcal R_L$ has $p^1_{CC} = p^2_{CC} = 1$, and it is a partner if
   and only if $\frac{b_1 p^1_{DC} + b_2 p^2_{DC}}{b_1 + b_2} \le 1 - \frac{c_1}{b_1+b_2}$,
   $\frac{b_1 p^1_{CD} + b_2 p^2_{CD}}{b_1+b_2} \le 1 - \frac{c_2}{b_1+b_2}$ and
   $\frac{b_1 p^1_{DD} + b_2 p^2_{DD}}{b_1+b_2} \le 1 - \frac{c_1+c_2}{b_1+b_2}$, where $XY$ is the profile with the
   co-player's action $X$ in game $1$ and $Y$ in game $2$.
4. Through the identification, the unlinked cooperation probabilities form a subset of the linked ones, a proper
   subset when $m \ge 2$.
5. For $m \ge 2$, the linked cooperation probabilities that are partners for some first move strictly include those
   of the unlinked strategies that are partners for some first move.

## Remarks

The source's claims beyond the statement above.

The source defines a Nash equilibrium as a strategy that is a best response to itself: with $\pi$ the payoff each player receives when both use that strategy, every other payoff $\tilde\pi$ obtainable against it has $\tilde\pi \le \pi$ (Supplementary Note 3), naming no error rate, while its Methods ("Multichannel games") take payoffs under implementation errors, which make the payoffs well-defined. Its proof of Proposition 1 (Supplementary Note 5) gives the payoff of a self-cooperative strategy against itself as $\sum_k (b_k - c_k)$ (Eq. (60)) and applies Akin's Lemma (Eqs. (49)–(50)) to $\mathbf p$ itself. Read with payoffs at a fixed error rate $\varepsilon > 0$, the characterizations fail; see the Expansion.

The source states the analogous characterizations for its other two classes of Nash equilibria (Methods; Supplementary Note 3, Propositions 2–3): a self-defective $\mathbf p \in \mathcal R_L$ is a *defector*, a Nash equilibrium self-defective in every game, iff $\sum_k b_k p^k_{\mathbf a} \le \sum_k c_k e^k_{\mathbf a}$ for all $\mathbf a$, and a strategy self-cooperative in game $k$ but self-defective elsewhere is a *game-$k$ semi-partner*, a Nash equilibrium of that kind, iff $b_k(1 - p^k_{\mathbf a}) - c_k(1 - e^k_{\mathbf a}) \ge \sum_{l \ne k} b_l p^l_{\mathbf a} - \sum_{l\ne k} c_l e^l_{\mathbf a}$ for all $\mathbf a$. Supplementary Note 2 says that for one game the two strategy spaces coincide (the first example after Eq. (6)), and it gives $\mathcal R_U$ the dimension $2m$ and $\mathcal R_L$ the dimension $m \cdot 2^m$; the main text states the strict inclusion of strategy spaces for its two games (after Eq. (3)). Why the strict comparisons of the statement need $m \ge 2$ is in the Expansion. With $m = 1$ the linked and unlinked conditions coincide and both reduce to $p_D \le 1 - c/b$, the maximum forgiveness of Generous Tit-for-Tat, so the classical repeated-game characterization is the special case of one channel. Under random strategy exploration the measure of partner strategies is larger in the linked case, especially when the games differ in benefit, while semi-partners and defectors become rarer; this is the mechanism behind the simulated increase in cooperation under linkage, in which evolving strategies reduce cooperation in *both* games after a defection in either — Linked Tit-for-Tat.

See also: [A linked partner more forgiving than any unlinked one](linked-multichannel-forgiving-partner.md); [A forgiving linked partner punishes in another game](linked-multichannel-forgiving-punishes-e.md); [A linked partner forgiving one game after defections in two](../linked-partner-forgiving-after-two-defec.md); [Linked and unlinked reactive strategies for one game](linked-multichannel-strategies-one-game.md); [When the unlinked reactive strategies are a proper subset](linked-multichannel-strategies-ssubset-i.md); [Partners for every first move](linked-multichannel-partners-every-first.md).

## Sources

- K. Donahue, O. P. Hauser, M. A. Nowak, C. Hilbe, "Evolving cooperation in multichannel games", *Nature Communications* 11 (2020), 3885, <https://doi.org/10.1038/s41467-020-17730-3> (PMC7403149). Methods, "Multichannel games" and "Analytical results for reactive strategies" (items 1–2); Results, "Characterization of partners, semi-partners, and defectors", Equations (4)–(5), and Supplementary Note 3, Propositions 1 and 4, Equation (28) and the remarks after it (items 1–3); Results, "An evolutionary framework for multichannel games", after Equation (3), and Supplementary Note 2, Equations (4)–(9) (item 4); Introduction and Discussion, on the larger set of partners under linkage (item 5); Supplementary Note 5, Akin's lemma and the proofs of Propositions 1 and 4.
