# Erdős–Selfridge criterion for positional games

If the winning sets $A$ of a positional game satisfy $\sum_A 2^{-|A|} < 1$, the player about to move can prevent the opponent from ever claiming a whole winning set; in particular fewer than $2^{n-1}$ winning sets of size $n$ cannot be forced by the first player, and $2^{n-1}$ sets can.

**Theorem (Erdős and Selfridge, 1973).** Let $\mathcal A$ be a finite family of finite sets, and let the board be $S = \bigcup_{A \in \mathcal A} A$. Two players alternately claim previously unclaimed elements of $S$, one element per move. Say that a player *completes* a set $A \in \mathcal A$ when it has claimed all elements of $A$.

- (i) If $\sum_{A \in \mathcal A} 2^{-|A|} < 1$, then the player who moves next has a strategy that prevents the other player from ever completing a set of $\mathcal A$.
- (ii) If every set of $\mathcal A$ has exactly $n \ge 1$ elements and $|\mathcal A| < 2^{n - 1}$, then the second player has a strategy that prevents the first player from ever completing a set of $\mathcal A$.
- (iii) For every $n \ge 1$ there is a family of $2^{n - 1}$ sets of size $n$ on which the first player can complete a set within its first $n$ moves; more generally, for any sizes $n_i$ with $\sum_i 2^{-n_i} \ge \frac{1}{2}$ there are sets $A_i$ with $|A_i| = n_i$ on which the first player has a winning strategy.

In Maker–Breaker terms, where Maker wins by completing a set and Breaker wins otherwise: (i) says that Breaker wins when Breaker moves first and $\sum_A 2^{-|A|} < 1$, and (ii) that Breaker wins against Maker moving first on $n$-uniform families with fewer than $2^{n-1}$ sets.

## Expansion

The blocking player uses a potential. For (ii), a set of $\mathcal A$ that still contains no element of the blocking player and has $j$ unclaimed elements receives value $2^{n - j}$; each unclaimed element receives the sum of the values of the live sets containing it; and the blocking player always claims an element of largest value. Let $C$ be the total value of live sets. After each move of the first player $C < 2^n$: the blocker's move removes the sets through the chosen element, decreasing $C$ by its value $V$, and the first player's next move doubles the value of each live set through the element it claims, increasing $C$ by some $V' \le V$ because $V$ was maximal. Since a completed set would have value $2^n$ on its own, the first player never completes a set. The same argument with values $2^{-u(A)}$, where $u(A)$ is the number of unclaimed elements of a live set $A$, gives (i), with total initial value $\sum_A 2^{-|A|} < 1$ and the blocker moving first. For (iii), let $G_1 = \{\{a_1\}\}$ and $G'_1 = \{\{b_1\}\}$; let $G_{n+1}$ consist of the sets of $G_n$ and of $G'_n$, each enlarged by a new element $a_{n+1}$, and $G'_{n+1}$ of the same sets enlarged by a new element $b_{n+1}$ instead, so that $G_n$ has $2^{n-1}$ sets of size $n$. On $G_n$ the first player takes $a_n$ first and then answers each claim of $a_i$ or $b_i$ by the other of the two; each move of the opponent blocks at most half of the remaining sets, and the first player completes a set on its $n$-th move.

Key unstated prerequisites needed before this node is ready for formalization:

- Positional games and Maker–Breaker games on finite hypergraphs, with the order of moves made explicit.
- The potential-function invariant over a round (one move of each player) and the comparison $V' \le V$.
- The recursive pairing construction for the sharpness statements.

## Depends on

- [Maker can force a win in the biased Maker-Breaker game](maker-can-force.md)
- [Maker wins the biased game with Breaker moving first](maker-wins-breaker-first.md)

## Proof depends on

- [Maker can force a win in the biased Maker-Breaker game](maker-can-force.md)
- [Maker wins the biased game with Breaker moving first](maker-wins-breaker-first.md)

## Sources

- Paul Erdős and John L. Selfridge, "On a combinatorial game", *Journal of Combinatorial Theory, Series A* 14(3), 1973, 298–301, [https://doi.org/10.1016/0097-3165%2873%2990005-8](https://doi.org/10.1016/0097-3165%2873%2990005-8) (the theorem $m^{*}(n) = 2^{n-1}$ and its proof on page 299 for (ii) and the first part of (iii); the subsequent "slightly more general result" on page 299 for (i) and the second part of (iii)).
