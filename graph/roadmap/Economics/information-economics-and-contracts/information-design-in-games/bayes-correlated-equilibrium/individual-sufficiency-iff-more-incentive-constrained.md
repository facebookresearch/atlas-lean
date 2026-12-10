# More information shrinks the Bayes correlated equilibrium outcomes

For a basic game $G$ and an information structure $S$, let $\mathrm{BCE}(G, S)$ be the set of Bayes correlated equilibrium outcomes $\nu : \Theta \to \Delta(A)$ of $(G, S)$ ([Bayes correlated equilibrium](bayes-correlated-equilibrium.md)). Call $S$ *more incentive constrained* than $S'$ if $\mathrm{BCE}(G, S) \subseteq \mathrm{BCE}(G, S')$ for every basic game $G$ with the given players and states.

**Theorem.** Let $S$ and $S'$ be information structures over the same finite set of players and the same finite set of states. Then $S$ is [individually sufficient](individual-sufficiency.md) for $S'$ if and only if $S$ is more incentive constrained than $S'$.

The direction from sufficiency to inclusion composes a BCE of $(G, S)$ with the combined structure that witnesses sufficiency: each obedience constraint under $S'$ is an average of obedience constraints under $S$. For the converse the source builds, for each $S$, a basic game and a BCE outcome that only structures for which $S$ is individually sufficient can reproduce. In contrast with Blackwell's feasibility ordering, more information here means more incentive constraints and so fewer equilibrium outcomes.

## Depends on

- [Bayes correlated equilibrium](bayes-correlated-equilibrium.md)
- [Individual sufficiency of information structures](individual-sufficiency.md)

## Proof depends on

Besides the definitions linked under Depends on, which carry the forward direction, the converse takes a finite ε-net of a simplex of beliefs, builds a game with quadratic scoring-rule payoffs, and passes to the limit as ε tends to 0. The limit uses compactness of the set of combined information structures, a finite product of simplices, and closedness of the sufficiency condition, a polynomial identity:

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)

## Sources

- D. Bergemann and S. Morris, "Bayes correlated equilibrium and the comparison of information structures in games", *Theoretical Economics* 11(2) (2016), 487–522, <https://doi.org/10.3982/te1808>: Section 4 (outcomes, Definition 7) and Theorem 2 with its proof.
