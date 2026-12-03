# Extreme points of a convex hull lie in the generating set

Let $E$ be a real vector space and $A \subseteq E$. Every extreme point of the convex hull $\operatorname{conv}(A)$ belongs to $A$. Here $a \in C$ is an *extreme point* of a set $C$ if, whenever $a$ lies in the open segment between two points $x_1, x_2 \in C$, $x_1 = a$ (and then $x_2 = a$).

## Depends on

None beyond the definitions on this page.

## Proof depends on

None beyond the statement prerequisites: $\operatorname{conv}(A) \setminus \{a\}$ is convex for an extreme point $a$, so if $a \notin A$ it would contain $\operatorname{conv}(A)$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `extremePoints_convexHull_subset`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Extreme.lean#L293-L298. Mathlib states it over a linearly ordered ring with densely ordered scalars and a torsion-free module, which covers real vector spaces.
