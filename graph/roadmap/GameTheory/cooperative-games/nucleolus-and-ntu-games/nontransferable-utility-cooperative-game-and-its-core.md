# Nontransferable-utility cooperative game and its core

An *NTU game* on a set $A$ of agents assigns to each finite coalition $S \subseteq A$ a set
$V(S) \subseteq \mathbb{R}^A$ of feasible utility vectors. This set is a cylinder: if two vectors
agree on $S$, either both belong to $V(S)$ or neither does.

For finite $A$, the *core* consists of the allocations $x \in V(A)$ for which no nonempty
coalition $S \subseteq A$ has a vector $y \in V(S)$ with $y_i > x_i$ for every $i \in S$.
This tests the grand coalition itself when it is nonempty. If $A$ is empty, the core is
$V(\emptyset)$.

For finite $A$, a collection $\mathcal B$ of nonempty coalitions is balanced if it admits
nonnegative real weights summing to one over the coalitions containing each agent. The game is
[balanced](is-balanced-iff.md) if and only if, for every such $\mathcal B$, any vector feasible
for every coalition in $\mathcal B$ is feasible for $A$. This includes coalitions of weight zero.
When $A$ is empty, the empty collection is balanced, so the condition requires
$V(\emptyset) = \mathbb{R}^A$.

## Sources

- Herbert E. Scarf, "The Core of an N Person Game", Econometrica, 1967.
- Lloyd S. Shapley, "On Balanced Games Without Side Payments", Mathematical Programming, Academic Press, 1973.
