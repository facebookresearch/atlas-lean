# Pipage and swap rounding over matroid polytopes

Every fractional point $y$ in a matroid base polytope $B(M)$ can be rounded without loss in the multilinear extension value to an integral base $B$ with $f(B) \ge F(y)$ (deterministically by pipage rounding or in expectation by swap rounding), combining with continuous greedy to give a $(1 - 1/e)$-approximation for monotone submodular maximization over a matroid.

Let $M = (E, \mathcal{I})$ be a finite matroid, let $f : 2^E \to \mathbb{R}$ be submodular with multilinear extension $F : [0, 1]^E \to \mathbb{R}$, and let $y \in B(M)$ (or $y \in P(M)$, extendable to a base when $f$ is monotone).

1. (**Deterministic pipage rounding**) If $f$ is monotone with nonnegative values, then repeatedly finding two fractional coordinates $i, j$ lying in a minimal tight set $T$ ($y(T) = r_M(T)$) and moving $y \mapsto y + t(\chi^{\{i\}} - \chi^{\{j\}})$ in whichever direction increases or preserves $F$ until a constraint becomes tight terminates in at most $O(|E|^2)$ steps at an integral base $B$ of $M$ satisfying $f(B) \ge F(y)$.
2. (**Randomized swap rounding**) Writing $y = \sum_{k=1}^m \beta_k \chi^{B_k}$ as a convex combination of bases $B_k$ of $M$ and iteratively merging pairs of bases via symmetric base-exchange swaps (keeping element $i \in B_1 \setminus B_2$ with probability $\beta_1 / (\beta_1 + \beta_2)$ and $j \in B_2 \setminus B_1$ otherwise) produces a random base $B$ of $M$ in polynomial time (requiring no value-oracle calls to $f$) such that $\mathbb{E}[f(B)] \ge F(y)$ (with two-sided Chernoff bounds for linear objectives and lower-tail concentration for monotone submodular objectives).
3. (**Matroid-constrained $(1 - 1/e)$-approximation**) Combining continuous greedy with pipage or swap rounding yields a polynomial-time randomized $(1 - 1/e)$-approximation in expectation (and $(1 - 1/e - \varepsilon)$ with high probability) for maximizing any nonnegative monotone submodular function subject to a matroid constraint.

## Proof idea

By exchange convexity of the multilinear extension along $\chi^{\{i\}} - \chi^{\{j\}}$, moving $y$ in a pair-exchange direction to either endpoint of the feasible segment inside $B(M)$ cannot decrease $F(y)$ (deterministically for pipage rounding, and in expectation for randomized swap rounding since the expected step preserves the marginal vector $y$ and every convex step raises $\mathbb{E}[F]$ by Jensen's inequality). For pipage rounding, uncrossing tight sets $y(S) = r_M(S)$ via submodularity of $r_M$ guarantees that the minimal tight set containing two fractional coordinates stays tight throughout the move, increasing the rank of tight constraints until $y$ is an extreme point of $B(M)$, which is an integral base by Edmonds' matroid polytope theorem. Combining with the continuous greedy guarantee $F(y(1)) \ge (1 - 1/e)\mathrm{OPT}$ yields (3).

## Depends on

- [Matroid independence polytope](../matroid-polytopes-and-polymatroids/matroid-independence-polytope.md)
- [Matroid polytope points obey rank inequalities](../matroid-polytopes-and-polymatroids/matroid-polytope-points-obey-rank-inequalities.md)
- [Matroid base polytope and the rank hyperplane](../matroid-polytopes-and-polymatroids/matroid-base-polytope-and-the-rank-hyperplane.md)
- [Continuous greedy algorithm for monotone submodular maximization](continuous-greedy-algorithm-guarantee.md)

## Proof depends on

- [Edmonds' matroid polytope theorem](../matroid-polytopes-and-polymatroids/edmonds-matroid-polytope-theorem.md)
- [Monotonicity and directional concavity of the multilinear extension](multilinear-extension-monotonicity-and-directional-concavity.md)
- [Continuous greedy algorithm for monotone submodular maximization](continuous-greedy-algorithm-guarantee.md)

## Sources

- A. A. Ageev and M. I. Sviridenko, "Pipage rounding: a new method of constructing algorithms with proven performance guarantee", *Journal of Combinatorial Optimization* 8(3) (2004), 307–328, <https://doi.org/10.1023/B:JOCO.0000038913.96607.c2>
- G. Calinescu, C. Chekuri, M. Pál, and J. Vondrák, "Maximizing a monotone submodular function subject to a matroid constraint", *SIAM Journal on Computing* 40(6) (2011), 1740–1766 (§3.3), <https://doi.org/10.1137/080733991>
- C. Chekuri, J. Vondrák, and R. Zenklusen, "Dependent randomized rounding via exchange properties of combinatorial structures", *Proceedings of the 51st Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, 2010, 575–584, <https://doi.org/10.1109/FOCS.2010.60>
