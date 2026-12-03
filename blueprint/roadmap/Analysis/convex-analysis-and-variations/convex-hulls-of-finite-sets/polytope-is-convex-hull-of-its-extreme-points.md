# A polytope is the convex hull of its finitely many extreme points

Let $F \subseteq \mathbb R^K$ be finite and let $P = \operatorname{conv}(F)$. Here $a \in P$ is an *extreme point* of $P$ if, whenever $a$ lies in the open segment between two points $x_1, x_2 \in P$, $x_1 = a$ (and then $x_2 = a$). Then the set $\operatorname{ext}(P)$ of extreme points of $P$ is a finite subset of $F$, and $P = \operatorname{conv}(\operatorname{ext}(P))$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Extreme points of a convex hull lie in the generating set](extreme-points-of-convex-hull-lie-in-generating-set.md)
- [The convex hull of a finite set is compact](convex-hull-of-finite-set-is-compact.md)
- [Krein–Milman theorem](../../banach-spaces/duality-and-weak-topologies/krein-milman.md)

Proof.

- $\operatorname{ext}(P) \subseteq F$ because extreme points of a convex hull lie in the generating set, so $\operatorname{ext}(P)$ is finite.
- $P$ is compact, being the convex hull of a finite set, and it is convex. $\mathbb R^K$ is a Hausdorff locally convex space, so by Krein–Milman $P$ is the closure of $\operatorname{conv}(\operatorname{ext}(P))$.
- $\operatorname{conv}(\operatorname{ext}(P))$ is the convex hull of a finite set, hence compact and therefore closed. So it equals its closure, which is $P$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `extremePoints_convexHull_subset` (https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Extreme.lean#L293-L298), `Set.Finite.isCompact_convexHull` (https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Topology.lean#L367-L371) and `closure_convexHull_extremePoints` (https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/KreinMilman.lean#L95-L97). The statement combines these three declarations as in the proof above. It is the finite-dimensional polytope case of Minkowski's theorem, which Dekel, Lipman and Rustichini (2009, Appendix B, proof of Claim 1) use.
