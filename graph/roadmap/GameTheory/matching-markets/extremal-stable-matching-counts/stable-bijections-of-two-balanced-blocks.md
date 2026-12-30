# Stable bijections of two balanced blocks

Let $P$ and $Q$ be complete strict preference profiles on disjoint two-sided markets with $m$ and $n$ agents per side, respectively. Combine them into a complete strict profile $T$ by preserving the internal orders and letting every agent rank all opposite-side agents in the same market before all outsiders. The ordering among outsiders may vary from agent to agent.

Restriction is a bijection from stable bijections for $T$ to pairs of stable bijections for $P$ and $Q$. Thus, writing $s$ for the number of stable bijections and $f(k)$ for its maximum over profiles with $k$ agents per side,

$$
s(T)=s(P)s(Q),\qquad f(m+n)\ge f(m)f(n).
$$

This includes a block of size zero, with one empty matching.

## Depends on

- [Blocking pair](../../../GraphTheory/matchings-and-flows/stable-marriage-problem/is-blocking-pair.md)
- [Stable matching](../../../GraphTheory/matchings-and-flows/stable-marriage-problem/is-stable-matching.md)
- [Max Stable Matching Count](../../../Combinatorics/elementary-enumeration/counting-stable-matchings/max-stable-matching-count.md)
- [Stable Matching Count](../../../Combinatorics/elementary-enumeration/counting-stable-matchings/stable-matching-count.md)

## Proof depends on

- A bijection between two finite sides leaves equally many agents of each side in a balanced block with partners outside that block.
- A real-valued function on a finite nonempty set attains its maximum.

## Expansion

Check the source for the market conventions. Use balance to produce an internal blocking pair if any agent has an external partner. Check the converse for each possible ordering of the outsiders.

## Sources

- Anna R. Karlin, Shayan Oveis Gharan and Robbie Weber, *A Simply Exponential Upper Bound on the Maximum Number of Stable Matchings*, arXiv:1711.01032v2, for the extremal question.
