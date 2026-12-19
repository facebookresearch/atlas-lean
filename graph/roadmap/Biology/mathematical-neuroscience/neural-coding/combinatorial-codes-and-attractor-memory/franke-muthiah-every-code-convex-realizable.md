# Franke-Muthiah every binary code is realizable by convex sets

Without openness or closedness requirements every combinatorial neural code can be realized by convex sets in a Euclidean space, so the known obstructions to convexity apply only to open or closed realizations.

Let $\mathcal C \subseteq 2^{[n]}$ be a code on $n$ neurons with $k$ nonempty codewords. A convex realization in $\mathbb{R}^d$ is a family of convex sets $U_1, \dots, U_n$ and a convex stimulus space $X \supseteq \bigcup_i U_i$ with $\mathcal C = \{\{i : x \in U_i\} : x \in X\}$; the sets need not be open or closed.

**Theorem (Franke and Muthiah, 2018).** Under the hypotheses above, suppose $k \ge 1$. If $\emptyset \notin \mathcal C$, then $\mathcal C$ has a convex realization in $\mathbb{R}^{k-1}$ with stimulus space $X = \bigcup_i U_i$, a $(k-1)$-simplex. If $\emptyset \in \mathcal C$ and $k \ge 2$, then $\mathcal C$ has a convex realization in $\mathbb{R}^{k-1}$ with $X$ a convex set strictly containing that simplex. If $\emptyset \in \mathcal C$ and $k = 1$, so $\mathcal C = \{\emptyset, c\}$, a realization needs two stimulus points and $\mathbb{R}^0$ does not suffice; one is $X = [0,1] \subset \mathbb{R}$ with $U_i = \{0\}$ for $i \in c$ and $U_i = \emptyset$ otherwise. Codes with $k = 0$ are $\{\emptyset\}$, realized by empty sets in any nonempty convex $X$, and the empty code, realized with $X = \emptyset$. In particular

$$
\mathcal C \text{ with } k \ge 1 \text{ nonempty words has a convex realization in } \mathbb{R}^{d}, \qquad d = \begin{cases} k - 1 & \text{unless } k = 1 \text{ and } \emptyset \in \mathcal C, \\ 1 & \text{if } k = 1 \text{ and } \emptyset \in \mathcal C . \end{cases}
$$

In contrast, codes such as those with local obstructions have no realization by convex open sets, so the distinction between general, open and closed convex realizations is essential.

## Depends on

None.

## Proof depends on

- [Neural codes and their realizations](../../../../Combinatorics/polytopes-simplicial-complexes/convex-and-good-cover-neural-codes/neural-codes-and-their-realizations.md)
- [Open realizations of neural codes](../../../../Combinatorics/polytopes-simplicial-complexes/convex-and-good-cover-neural-codes/exists-open-realization.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Neural codes and realizations by arbitrary convex sets.
2. Explicit convex construction for an arbitrary code.
3. Dimension bound for the construction and comparison with open and closed convexity.

## Sources

- [M. K. Franke and S. Muthiah, *Every binary code can be realized by convex sets*, Adv. in Appl. Math. 99 (2018), 83-93](https://doi.org/10.1016/j.aam.2018.04.004)
