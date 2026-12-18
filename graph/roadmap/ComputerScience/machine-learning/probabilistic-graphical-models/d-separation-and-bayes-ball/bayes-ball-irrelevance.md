# Bayes-ball identifies the D-separated nodes

In a structured belief network $(V,E,F)$, take any $X,Y,Z \subseteq V$, allowing empty sets
and intersections. Run Bayes-ball with top and bottom marks from $X$ with observations $Z$.
Its set $I$ of nodes without a bottom mark satisfies

$$
Y \subseteq I \quad\Longleftrightarrow\quad Z \text{ D-separates } X \text{ from } Y.
$$

In other words, $I$ consists exactly of the nodes $y \in V$ for which no active trail given
$Z$ joins $X$ to $\{y\}$. Activity here tests the endpoints too.

## Depends on

- [Acyclic directed graph](../../../graph-algorithms/traversal-and-connectivity/topological-sorting/is-acyclic.md)
- [Functional determination in a belief network](functional-determination.md)
- [D-separation in a structured belief network](structured-d-separation.md)
- [Bayes-ball with top and bottom marks](bayes-ball-marking.md)

## Sources

- R. D. Shachter, [*Bayes-Ball: The Rational Pastime (for Determining Irrelevance and Requisite Information in Belief Networks and Influence Diagrams)*](https://arxiv.org/pdf/1301.7412v1), UAI 1998, §2.4, Theorem 1, p. 482, and §§3.2–3.3, Algorithm 2, step 4 and Theorem 2 with its proof, p. 484 (graph criterion for the bottom marks).
