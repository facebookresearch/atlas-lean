# Envy-cycle elimination yields EF1 allocations for monotone valuations

Let $N$ be a finite nonempty set of $n$ agents and $G$ a finite set of $m$ goods, and let each agent $i$ have a monotone valuation $v_i$, a function from the subsets of $G$ to $\mathbb R$ with $v_i(S) \le v_i(T)$ whenever $S \subseteq T$. A partial allocation gives each good to at most one agent, and $A_i$ is agent $i$'s bundle. Agent $i$ *envies* agent $j$ if $v_i(A_i) < v_i(A_j)$; $j$ is a *source* if no agent envies $j$; an *envy cycle* is a sequence of $k \ge 2$ distinct agents, each envying the next and the last envying the first; and $A$ is *EF1* if for all agents $i, j$ with $A_j \ne \emptyset$ there is a good $g \in A_j$ with $v_i(A_j \setminus \{g\}) \le v_i(A_i)$. The maximum marginal value $\alpha_i$ of agent $i$ is the largest of $0$ and the gains $v_i(S \cup \{g\}) - v_i(S)$ over goods $g$ and bundles $S$.

The *envy-cycle elimination procedure* takes the goods in a list in which each good appears exactly once, starting from the empty allocation. While goods remain, it takes one of two steps: if no agent is a source, it rotates the bundles along an envy cycle, each agent on the cycle receiving the bundle of the agent it envies; if some agent is a source, it gives the next good of the list to a source.

**Theorem.** Every sequence of such steps is finite, and every sequence from the empty allocation that cannot be extended has allocated every good. A run that allocates every good exists, and every such run ends with a complete allocation that is EF1, performs at most $m\,n\,(n-1)$ rotations, and satisfies $v_i(A_j) - v_i(A_i) \le \alpha_i$ for all agents $i$ and $j$.

## Remarks

In the source (Lipton, Markakis, Mossel and Saberi, Section 2), each player has a non-negative monotone utility function on the subsets of the goods, and Theorem 2.1 says that there is an allocation whose maximum envy is at most the maximum marginal utility $\alpha$ of the goods. Its proof allocates the goods one at a time, each to a player whom nobody envies, after removing the cycles of the envy graph by the procedure of Lemma 2.2, which exchanges bundles along a cycle and decreases the number of edges of the envy graph; it bounds the number of cycle removals by $O(nm)$. Here the rotations stop as soon as an unenvied agent exists, and each agent's envy is bounded by its own maximum marginal value. At least one agent is implicit in the source: an allocation is a partition $A = (A_1, \dots, A_n)$ of the goods with $\bigcup_{p=1}^n A_p = M$ (Section 2), which does not exist when there are goods and no player. Plaut and Roughgarden (Section 1.2, Section 2 and Definition 2.2) note that the algorithm of Lipton et al. finds an EF1 allocation for general valuations, normalized and monotone.

For $n$ agents with arbitrary monotone valuations over $m$ indivisible goods, the Lipton–Markakis–Mossel–Saberi procedure, which allocates goods one at a time to an unenvied agent and, when every agent is envied, rotates bundles backwards along a cycle of the envy graph, terminates with a complete allocation that is envy-free up to one good. It performs at most $m n (n - 1)$ cycle eliminations, and every agent's envy is bounded by its maximum marginal value of a single good.

## Proof sketch

Giving a good to an unenvied agent preserves EF1, since removing that good removes any new envy. Rotating along an envy cycle strictly increases the utilities of agents on the cycle, preserves EF1 and strictly decreases the number of envy edges, which bounds the number of rotations per good.

## Sources

- Richard J. Lipton, Evangelos Markakis, Elchanan Mossel and Amin Saberi, "On Approximately Fair Allocations of Indivisible Goods", Proceedings of the 5th ACM Conference on Electronic Commerce (EC 2004), 2004: Section 2 (the model, the envy graph, Theorem 2.1 and Lemma 2.2, and the running time).
- Benjamin Plaut and Tim Roughgarden, "Almost Envy-Freeness with General Valuations", SIAM Journal on Discrete Mathematics, 2020; numbers from arXiv:1707.04769v3, <https://arxiv.org/abs/1707.04769v3>: Section 1.2 and Section 2 with Definition 2.2 (general valuations and EF1).
