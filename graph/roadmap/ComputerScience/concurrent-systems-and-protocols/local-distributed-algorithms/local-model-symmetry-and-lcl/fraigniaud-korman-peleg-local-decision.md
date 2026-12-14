# Randomized and nondeterministic local decision: the threshold $p^2 + q = 1$

In local decision every node of a LOCAL network inspects its neighbourhood, and the network accepts when all nodes say yes. Randomization with success probabilities $p$ on legal and $q$ on illegal instances decides more than deterministic $o(n)$-round algorithms when $p^2 + q \le 1$, but not for hereditary languages when $p^2 + q > 1$.

**Theorem (Fraigniaud, Korman and Peleg, 2013).** A *configuration* $(G, x)$ is a connected graph $G$ with a local input $x(v) \in \{0,1\}^*$ at every node, and a *distributed language* is a decidable set of configurations. Nodes get arbitrary distinct integer identities and run in the LOCAL model. An algorithm *decides* $L$ if for every configuration and every identity assignment all nodes output yes when $(G, x) \in L$ and some node outputs no when $(G, x) \notin L$; $\mathrm{LD}(t)$ is the class of languages decided in at most $t$ rounds, and $\mathrm{LD}(O(t)) = \bigcup_{c} \mathrm{LD}(c\,t)$. For $p, q \in (0, 1)$, $\mathrm{BPLD}(t, p, q)$ is the class of languages with a randomized $t$-round algorithm, in which every node has its own private source of random bits independent of all other nodes', such that, for every configuration and identity assignment, all nodes say yes with probability at least $p$ on members and some node says no with probability at least $q$ on non-members. $L$ is *hereditary* if every configuration $(G[U], x|_U)$ with $U \subseteq V(G)$ and $G[U]$ connected is in $L$ whenever $(G, x)$ is. In $\mathrm{NLD}(t)$ and $\mathrm{BPNLD}(t, p, q)$ the nodes additionally receive certificates, which for members may depend on $(G, x)$ but not on the identities and must lead to acceptance (with probability at least $p$), while on non-members every certificate must lead to rejection (with probability at least $q$). Then:

1. For all $p, q \in (0, 1)$ with $p^2 + q \le 1$, the language Unique-Leader of configurations in which every input is $0$ or $1$ and at most one node has input $1$ belongs to $\mathrm{BPLD}(0, p, q)$ but not to $\mathrm{LD}(t)$ for any $t = o(n)$.
2. If $L$ is hereditary, $t$ is any function, $p, q \in (0, 1)$ are constants with $p^2 + q > 1$, and $L \in \mathrm{BPLD}(t, p, q)$, then $L \in \mathrm{LD}(O(t))$.
3. $\mathrm{LD}(t) \subseteq \mathrm{NLD}(t)$ for every $t$, and the inclusion is strict for every $t$ with $t \ge 1$ and $t = o(n)$; some language lies outside $\mathrm{NLD}(t)$ for every $t = o(n)$; and for $p, q \in (0, 1)$ with $p^2 + q \le 1$ every distributed language belongs to $\mathrm{BPNLD}(1, p, q)$.

## Expansion

For part 1, a node whose input is not in $\{0, 1\}$ says no; a node with input $0$ says yes; a node with input $1$ says yes with probability $p$, using its own coin. On members, all nodes accept with probability at least $p$; on a configuration with a malformed input some node rejects with probability $1$; and with $k \ge 2$ nodes of input $1$, some node rejects with probability at least $1 - p^k \ge 1 - p^2 \ge q$, by independence of the coins. Deterministically, two far-apart leaders cannot be detected in $o(n)$ rounds. Part 2 is the main technical result: from a randomized decider for a hereditary language with $p^2 + q > 1$ one builds a deterministic algorithm with $O(t)$ rounds, using a splitting of configurations into a separator and two parts at distance large compared with $t$ and the independence of the coin tosses in far-apart regions; heredity guarantees that the relevant sub-configurations of legal configurations are legal.

For part 3, the language of trees is in $\mathrm{NLD}(1)$, certified by tree distances to an arbitrary node, but not in $\mathrm{LD}(t)$ for $t = o(n)$; the certificate check uses one round, which is why $t \ge 1$ is required. The language InpEqSize, in which every node's input equals the number of nodes, is outside $\mathrm{NLD}(t)$ for $t = o(n)$. For the universal statement, the certificate of a member $(G, x)$ is a description of a configuration $(H, x_H)$ isomorphic to it, with vertices numbered $1, \dots, n$, together with the number of each node. Each node checks that the described configuration is in $L$ (decidable), that its own input equals the described input of its number, and that its neighbours carry pairwise distinct numbers forming exactly the described neighbourhood of its number; these conditions make the numbering a locally bijective map from $G$ onto the connected configuration $H$, so $G$ is a covering of $H$ and is isomorphic to it exactly when only one node carries number $1$. Merely matching sets of neighbour numbers without distinctness would allow different ports to collapse onto one neighbour. Uniqueness of number $1$ is then checked randomly as in part 1: every node with number $1$ says yes with probability $p$, so a covering with $k \ge 2$ copies is rejected with probability at least $1 - p^2 \ge q$.

Key unstated prerequisites needed before this node is ready for formalization:

- A formal LOCAL model with identity assignments quantified universally, randomized nodes with independent coins, and certificates independent of identities.
- The splitter construction and its structural lemma used in the proof of part 2.
- Indistinguishability arguments for $o(n)$-round deterministic and nondeterministic algorithms (for Unique-Leader, trees and InpEqSize).
- Lifts (coverings) of configurations: a consistently numbered map whose neighbourhoods agree with $(G, x)$ is a lift of $(G, x)$.

## Depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)

## Proof depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)
- [Covering maps preserve LOCAL executions; no anonymous leader election](covering-maps-preserve-local-executions-no-anonymous-leader-election.md)

## Sources

- Pierre Fraigniaud, Amos Korman and David Peleg, "Towards a complexity theory for local distributed computing", *Journal of the ACM* 60(5), 2013, 1–26, [https://doi.org/10.1145/2499228](https://doi.org/10.1145/2499228) (abstract, which states parts 1 and 2 for $p, q \in (0, 1)$ and the nondeterminism results of part 3).
- Pierre Fraigniaud, Amos Korman and David Peleg, "Local Distributed Decision", arXiv version of the conference paper, [https://arxiv.org/abs/1011.2152v2](https://arxiv.org/abs/1011.2152v2) (Definitions 2.1–2.5; Section 1.1 for the Unique-Leader example; Theorem 3.1; Theorems 4.1, 4.2 and 4.3; Corollary 4.4).
