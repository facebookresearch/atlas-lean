# Chickering: greedy equivalence search is consistent in the large-sample limit

Greedy equivalence search, which adds and then deletes single edges between Markov equivalence classes using a consistent score, returns the true equivalence class in the large-sample limit under faithfulness.

**Theorem (Chickering).** Let the data be $n$ i.i.d. samples from a law $P$ that is faithful to some DAG $D^\ast$, and let $S$ be a score on DAGs that is score-equivalent (Markov-equivalent DAGs score equally) and locally consistent: asymptotically almost surely, adding an edge $a\to b$ strictly increases the score if $X_a\not\perp\!\!\!\perp X_b\mid X_{\mathrm{pa}(b)}$ under $P$, and strictly decreases it otherwise. Greedy equivalence search starts from the empty graph's class, repeatedly moves to the neighbouring equivalence class obtained by one edge insertion that most increases the score while some insertion increases it, and then repeatedly applies the best single edge deletion while some deletion increases it. Then, with probability tending to one as $n\to\infty$, the output is the equivalence class of $D^\ast$. For regular, correctly specified models, BIC on curved exponential families and the BDeu score for discrete DAG models with strictly positive tables satisfy the hypotheses. Positivity matters: two constant binary variables are faithful to the empty graph, but adding an edge raises their BDeu score by a term of order $\log n$.

## Expansion

In the forward phase, local consistency forces the search to continue until the current class contains an independence map of $P$, and Meek's conjecture (proved by Chickering) shows that from any independence map there is a sequence of single-edge deletions and covered reversals reaching $D^\ast$ in which each deletion increases the score. A good expansion adds pages for score equivalence and local consistency, the insertion and deletion operators on equivalence classes, and the transformational lemma for independence maps.

## Depends on

- [Score equivalence of BDe](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/bde-score-eq-of-markov-equivalent.md)
- [Chickering's transformational characterization](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/refl-trans-gen-covered-reversal-of-marko.md)
- [Verma–Pearl characterization of Markov equivalence for Bayesian networks](../verma-and-pearl-same-d-separations-give-the-same/markov-equivalent-iff-d-separated-iff.md)

## Proof depends on

- [Score equivalence of BDe](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/bde-score-eq-of-markov-equivalent.md)
- [Chickering's transformational characterization](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/refl-trans-gen-covered-reversal-of-marko.md)
- [Verma–Pearl characterization of Markov equivalence for Bayesian networks](../verma-and-pearl-same-d-separations-give-the-same/markov-equivalent-iff-d-separated-iff.md)
- [Faithfulness](../the-pc-adjacency-phase-over-an-abstract-independ/faithful.md)

## Sources

- D. M. Chickering, *Optimal structure identification with greedy search*, Journal of Machine Learning Research 3:507-554, 2002. Theorem 4 (Section 4). [https://www.jmlr.org/papers/v3/chickering02b.html](https://www.jmlr.org/papers/v3/chickering02b.html)
