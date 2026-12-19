# Cells and neighbours in partial monitoring

In a finite partial-monitoring game, let $\Delta_d$ consist of the vectors in $\mathbb R^d$ with nonnegative entries summing to $1$. For each action $a\in[k]$, let $\ell_a$ denote its loss row. The cell decomposition of this outcome simplex consists of the sets

$$
C_a=\{u\in\Delta_d:\langle\ell_a,u\rangle\le\langle\ell_b,u\rangle\text{ for every }b\in[k]\},\qquad a\in[k],
$$

where the brackets denote the Euclidean inner product. An action with empty cell is **dominated**. For a nonempty cell use the dimension of its affine hull: the action is **Pareto optimal** if this dimension is $d-1$ and **degenerate** otherwise. Distinct actions with identical loss rows are **duplicates**, irrespective of their signals.

Two Pareto-optimal actions $a,b$ are **neighbours** when their cells meet in a nonempty set of affine dimension $d-2$. Here the subtraction is in the integers, so for $d=1$ there are no neighbours. Pareto-optimal duplicates share a full-dimensional cell and are not neighbours. The actions incident to a neighbouring pair are

$$
N_{ab}=\{c\in[k]:C_a\cap C_b\subseteq C_c\}.
$$

## Depends on

- [Minimax regret in a finite partial-monitoring game](partial-monitoring-minimax-regret.md)
- [Standard simplex](../../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md)
- [Affine dimension of a set](../../../../../../Geometry/discrete-geometry/part-01/platonic-solids-and-regular-polytopes/face-dim.md)

## Proof depends on

None.

## Sources

- T. Lattimore and C. Szepesvári, [*Bandit Algorithms*][lattimore2020banditonline], Cambridge University Press (2020), authors’ free online edition (PDF dated 12 August 2024), §37.2.1, pp. 483–484 (cells, action types, neighbours and incidence), and §37.9, Note 4, p. 504 (dimension).
- G. Bartók, D. Foster, D. Pál, A. Rakhlin and C. Szepesvári, [*Partial monitoring: classification, regret bounds, and algorithms*][bartok2014partialmonitoringms], authors’ manuscript of 16 May 2014, §2, Definitions 1 and 3, pp. 4–5 (cell decomposition and neighbourhood action set).

[bartok2014partialmonitoringms]: https://sites.ualberta.ca/~szepesva/papers/partial_monitoring-mor.pdf
[lattimore2020banditonline]: https://tor-lattimore.com/downloads/book/book.pdf
