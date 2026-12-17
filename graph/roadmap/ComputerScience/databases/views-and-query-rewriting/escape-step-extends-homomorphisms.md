# An Escape step can extend a homomorphism

Let $\Sigma$ be a finite alphabet and let $\Gamma=\Sigma\times\{\mathrm{red},\mathrm{green}\}$, with two distinct color tags. Let $T$ be a set of pairs $(X,Y)$ of regular languages over $\Gamma$ containing only words of positive length; a language itself may be empty. A language over $\Gamma$ is regular if it is the set of words accepted by a deterministic automaton with finitely many states, a designated start state, a designated set of accepting states, and exactly one transition from each state on each letter of $\Gamma$. The automaton reads the word from the start state and accepts it exactly when the run ends in one of the accepting states.

A graph over $\Gamma$ has one directed edge relation per label and may be infinite. For such a graph $N$, write $L_N(x,y)$ if a finite directed walk from $x$ to $y$ has its label word in $L$. Say that $N$ satisfies $T$ if $X_N(x,y)$ implies $Y_N(x,y)$ for every $(X,Y)\in T$ and every pair of vertices $x,y$ of $N$. A homomorphism is a vertex map that preserves each directed edge relation.

Suppose $M$ satisfies $T$ and $h:D\to M$ is a homomorphism. For every $(X,Y)\in T$ and every $x,y$ in $D$ with $X_D(x,y)$ but not $Y_D(x,y)$, it is possible to choose one word from $Y$ and add a walk from $x$ to $y$ labeled by that word. Each added walk has fresh, pairwise distinct internal vertices, disjoint from $D$ and from the internal vertices of all other added walks. The choices can be made together so that $h$ extends to a homomorphism from the union of $D$ and the added walks into $M$. If there are no such requests, the union is just $D$.

## Depends on

- [Graph databases and regular path queries](../datalog/graph-databases-and-regular-path-queries.md)

## Proof depends on

None.

## Sources

- Grzegorz Głuch, Jerzy Marcinkowski and Piotr Ostropolski-Nalewaja, "Can One Escape Red Chains? Regular Path Queries Determinacy is Undecidable", Proceedings of the 33rd Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2018), pp. 492–501, 2018, doi:10.1145/3209108.3209120; arXiv:1802.01554v1, Section III-A (regular constraints and path addition), p. 4, and Section III-C, Lemma III.6 and its proof, pp. 5–6.
