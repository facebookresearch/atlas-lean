# Model templates for computational strategies

A *model template* $\mathcal M=(M_1,M_2,\ldots)$ is a nonempty countable family of finite concurrent games with imperfect information, repetitions allowed. All games have the same finite nonempty player set $I$ and draw their actions and atomic propositions from common sets. A family may consist of just one game. For model checking the common proposition vocabulary is countable.

Each game $M$ has a finite nonempty state set $Q$, an initial state $q_0$, a finite nonempty action set $D$ and a valuation $V$ assigning each proposition the set of states where it holds. For each player $a$, an equivalence relation $\sim_a$ on $Q$ determines the observations $[q]_a$. The set $R_a(q)\subseteq D$ of available actions is nonempty and constant on each such class. At $q$ all players move simultaneously: for each profile $b\in\prod_{a\in I} R_a(q)$ the transition table specifies exactly one successor $t(q,b)$.

**Representation.** Fix orders on players, states and actions. Use binary indices, representing an observation by the least state in its class. The strategy input alphabet is $\{0,1,\#\}$. Lists, including tuples and enumerations of sets, have delimiters `#00#` and `#01#` and separator `#`.

For definiteness this page numbers from zero without leading zeros and uses natural numbers for proposition names. It lists a game as the tuple of players, states, initial state, proposition names used, valuation, actions, repertoires, transitions and observation relations, in that order. Tables list their argument and value tuples in argument order; sets and relations list their entries in lexicographic order. Valuations list the true proposition-state pairs, with unlisted pairs false. These layout choices fix a finite presentation for the games used in model checking.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Concurrent Game](../../../../Logic/temporal-logic/strategy-logic/concurrent-game.md)
- [ATL with strategy contexts](../../../../Logic/temporal-logic/strategy-logic/atl-with-strategy-contexts.md)

## Sources

- Catalin Dima and Wojciech Jamroga, *Computationally Feasible Strategies*, AAMAS 2023, version read: [arXiv:2310.17234v1](https://arxiv.org/pdf/2310.17234v1), §2, Definition 2.1 and the observation convention (PDF p. 2); §3.1, Definition 3.1 (PDF pp. 2–3); §3.2, Remark 1 (PDF p. 3, representation); §5.1 and the opening of §5.3 (PDF p. 6, proposition vocabulary and singleton case).
- Proceedings edition: [AAMAS 2023](https://doi.org/10.65109/xzdv5972), pp. 784–792 (not read; unverified).
