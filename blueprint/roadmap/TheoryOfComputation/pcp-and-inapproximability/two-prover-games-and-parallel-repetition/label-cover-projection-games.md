# Label Cover (projection games)

A _Label Cover_ instance consists of a bipartite multigraph with finite left vertices `$U$`, finite right vertices `$W$` and a finite nonempty edge set `$E$` with endpoint maps `$left : E \to U$` and `$right : E \to W$` (parallel edges, with possibly different projections, allowed), finite nonempty label sets `$\beta$` (left) and `$\gamma$` (right), and for each edge `$e$` a projection `$\pi_e : \beta \to \gamma$`. A labelling `$\ell : U \to \beta$`, `$r : W \to \gamma$` satisfies `$e$` when `$\pi_e(\ell(left(e))) = r(right(e))$`. The score of a labelling is the fraction of satisfied edges, and the value of the instance is the attained maximum over labellings of that fraction. For `$0 < s < c \le 1$`, `$\mathrm{GapLabelCover}_{\beta, \gamma}(c, s)$` is the promise problem of distinguishing value at least `$c$` from value at most `$s$`. Label Cover is the projection case of a two-prover game in which the referee picks a uniform edge, giving each edge probability `$1/|E|$`, runs that edge's point-mass game checking the projection, and uses one common pair of local answer functions for all sampled edges, with the maximum taken after averaging over edges.

## Expansion

Statement prerequisites:

- [Two-prover one-round game and its value](two-prover-one-round-game.md)
- [2CSP instances](../dinur-s-gap-amplification/cspinstance.md)

## Sources

- S. Arora and B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009.
- J. Håstad, "Some Optimal Inapproximability Results", Journal of the ACM 48(4), 2001.
