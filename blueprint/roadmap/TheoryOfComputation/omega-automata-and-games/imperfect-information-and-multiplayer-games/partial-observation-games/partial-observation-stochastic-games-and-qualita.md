# Partial-observation stochastic games

A *concurrent stochastic game of partial observation* is a tuple $G = \langle S, A_1, A_2, \delta, \mathcal{O}_1, \mathcal{O}_2 \rangle$
with a finite set $S$ of states, finite action sets $A_1, A_2$, a probabilistic transition function
$\delta : S \times A_1 \times A_2 \to \mathcal{D}(S)$ with rational probabilities, and for $i = 1, 2$ a partition
$\mathcal{O}_i$ of $S$ into *observations*; $\mathrm{obs}_i(s)$ is the block containing $s$.

The special cases of these games (complete and one-sided complete observation, turn-based and deterministic games,
POMDPs), their plays, pure, randomized and observation-based strategies, parity, Büchi and coBüchi objectives,
visibility, and almost-sure and positive winning are on the pages of
[plays, strategies and qualitative winning](plays-strategies-and-winning/README.md).

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, "Randomness for free", *Information and Computation* 245:3–16, 2015, doi:10.1016/j.ic.2015.06.003; conference version in *Mathematical Foundations of Computer Science 2010*, Lecture Notes in Computer Science 6281, pp. 246–257, Springer, 2010, doi:10.1007/978-3-642-15155-2_23. Section 2 of the version arXiv:1006.0673v3 (games of partial observation).
