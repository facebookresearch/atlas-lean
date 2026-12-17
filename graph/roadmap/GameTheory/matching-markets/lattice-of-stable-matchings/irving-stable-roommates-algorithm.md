# Irving's stable roommates algorithm

For the stable roommates problem with an even number of agents and strict complete preferences, an algorithm running in time quadratic in the number of agents either finds a stable matching or correctly reports that none exists.

**Theorem (Irving, 1985).** Let $n\ge2$ be even and let each of $n$ agents have a strict total order over the other $n-1$ agents. A perfect matching $\mu$ of the agents is stable if there are no two agents $a\ne b$, not matched to each other, who each prefer the other to their partner in $\mu$. There is an algorithm that runs in $O(n^2)$ time and either outputs a stable matching or correctly reports that no stable matching exists. Unlike the stable marriage problem, an instance may have no stable matching.

## Expansion

The algorithm maintains a preference table, a sublist of each agent's list, with the symmetry property that $b$ is on $a$'s list exactly when $a$ is on $b$'s list. Phase one is a proposal sequence: each agent proposes to the first agent on its list that has not rejected it, and each agent holds its best proposal so far and rejects the others. If some agent is rejected by everyone, no stable matching exists. Otherwise every agent holds a proposal, and the lists are reduced by deleting, for each agent, everyone it ranks below the proposer it holds, with the symmetric deletions; no stable matching uses a deleted pair, so every stable matching lies in the phase-one table. Phase two works on a table in which some list has length at least two. It finds a rotation: a cyclic sequence $(x_0,y_0),\dots,(x_{r-1},y_{r-1})$ in which $y_i$ is first and $y_{i+1}$ second on $x_i$'s list and $x_{i+1}$ is last on $y_{i+1}$'s list, indices modulo $r$. Eliminating the rotation makes each $y_{i+1}$ delete every agent after $x_i$ on its list, with the symmetric deletions, so that $y_{i+1}$ becomes $x_i$'s first entry. The key lemma states that if the table before an elimination contains a stable matching, then so does the table after it; elimination preserves the existence of a stable matching in the table, not the set of all stable matchings. If some list becomes empty, the table contains no stable matching, and by the lemma the instance has none. If every list has length one, the table pairs the agents into a stable matching. Each deletion removes table entries, which gives the $O(n^2)$ bound.

Key unstated prerequisites needed before this node is ready for formalization:

- the phase-one proposal sequence and the stable-table properties of its output
- rotations in a stable table and the lemma that eliminating an exposed rotation preserves the existence of a stable matching in the table
- termination cases: an empty list, or all lists of length one

## Depends on

None.

## Proof depends on

None.

## Sources

- Robert W. Irving, "An efficient algorithm for the “stable roommates” problem", Journal of Algorithms 6(4), 1985, pp. 577–595, [https://doi.org/10.1016/0196-6774(85)90033-1](https://doi.org/10.1016/0196-6774%2885%2990033-1) (main theorem).
