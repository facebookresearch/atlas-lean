# Minimax regret rates for finite partial-monitoring games

For a finite partial-monitoring game $G$, the classification of the minimax expected regret $R_n^*(G)$ is as follows:

- With no neighbouring pair, $R_n^*(G)=0$ at every horizon. Some action has the whole outcome simplex as its cell and playing it every round incurs zero regret.
- With at least one neighbouring pair and local observability, $R_n^*(G)=\Theta(\sqrt n)$.
- With global but not local observability, $R_n^*(G)=\Theta(n^{2/3})$.
- Without global observability, $R_n^*(G)=\Omega(n)$.

The rates are for $n\to\infty$ with constants allowed to depend on $G$. The classification includes games with degenerate or duplicate actions.

## Depends on

- [Minimax regret in a finite partial-monitoring game](partial-monitoring-minimax-regret.md)
- [Cells and neighbours in partial monitoring](partial-monitoring-cells-and-neighbours.md)
- [Signal matrices and observability in partial monitoring](partial-monitoring-observability.md)
- [Standard simplex](../../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md)

## Proof depends on

- [Loss rows of actions incident to a neighbouring pair](losses-of-incident-actions.md)
- [Unbiased estimates of loss differences from signals](unbiased-loss-difference-estimates.md)
- [A loss-separating direction invisible to incident actions](direction-invisible-to-incident-actions.md)

## Expansion

- Establish simplex coverage by a set of Pareto-optimal actions without duplicates, the connectedness of its neighbour graph and the paths between distinct Pareto-optimal loss rows needed to combine estimates, treating duplicates explicitly (compare Lemma 37.7, p. 484, with the in-tree over a set without duplicates in §37.6, p. 497).
- Derive the whole-simplex action and the zero-regret case when there are no neighbours; the proof of Theorem 37.22, p. 503, asserts the existence of that action without an argument.
- State the optimisation that sets the sampling distribution in Algorithm 26 and prove its global and local upper bounds, including the loss normalisation. The local bound needs Lemmas 37.20 and 37.21, pp. 500–501, whose printed proofs treat only games without degenerate or duplicate actions; the general case is Exercise 37.11, p. 509.
- Complete the change-of-measure lower bound for globally but not locally observable games, including the divergence decomposition (Exercise 37.16, p. 510) and the final choice of perturbation size (Exercise 37.7, p. 509).
- Supply the square-root lower bound for locally observable games with neighbours, using two actual points of the simplex on opposite sides of $C_a\cap C_b$ at a distance $\Delta>0$ of order $n^{-1/2}$ from a point of that face, and the indistinguishable alternatives for the linear lower bound without global observability (Theorems 37.14 and 37.13, left as Exercises 37.8 and 37.9, p. 509).

## Sources

- T. Lattimore and C. Szepesvári, [*Bandit Algorithms*][lattimore2020banditonline], Cambridge University Press (2020), authors’ free online edition (PDF dated 12 August 2024), §37.3, Theorem 37.11, p. 487 (all four rates); §37.6, p. 497 (paths on a cover without duplicate actions); §37.4, Theorems 37.12–37.14, pp. 488–492, and §37.11, Exercises 37.7–37.9, 37.11 and 37.16, pp. 509–510 (lower bounds and remaining steps); §37.5, Algorithm 26 and Theorems 37.15–37.17, pp. 494–496 (policy and upper bounds, with losses in $[0,1]$ for the last two theorems); §37.7, Lemmas 37.20–37.21, pp. 500–501 (proofs given without degenerate or duplicate actions); §37.8, Theorem 37.22, p. 503 (zero regret); §37.10, p. 507 (history).
- G. Bartók, D. Foster, D. Pál, A. Rakhlin and C. Szepesvári, [*Partial monitoring: classification, regret bounds, and algorithms*][bartok2014partialmonitoringms], authors’ manuscript of 16 May 2014, §3, Definition 7 and the adversarial classification theorem, p. 8 (non-degenerate games only).
- G. Bartók, D. P. Foster, D. Pál, A. Rakhlin and C. Szepesvári, [*Partial Monitoring: Classification, Regret Bounds, and Algorithms*][bartok2014partialmonitoring], Mathematics of Operations Research 39(4), 967–997 (2014), adversarial classification theorem (not read; unverified).
- T. Lattimore and C. Szepesvári, [*Bandit Algorithms*][lattimore2020bandit], Cambridge University Press (2020), print edition, §§37.2 and 37.4 and Theorem 37.11 (not read; unverified).

[bartok2014partialmonitoring]: https://doi.org/10.1287/moor.2014.0663
[bartok2014partialmonitoringms]: https://sites.ualberta.ca/~szepesva/papers/partial_monitoring-mor.pdf
[lattimore2020bandit]: https://doi.org/10.1017/9781108571401
[lattimore2020banditonline]: https://tor-lattimore.com/downloads/book/book.pdf
