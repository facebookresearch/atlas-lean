# Radius derivatives under an analytic ball expansion

Let $m\geq 2$ and let $c(t)=(c_i(t))_{i=1}^N$, with $N\geq 1$, be an analytic motion in $\mathbb R^m$ on $0\leq t\leq 1$. Assume the centers are pairwise distinct throughout the motion and that every pairwise distance is nondecreasing. Fix positive radii $r_i$. For $s>0$, let $U_m(t;s)$ and $I_m(t;s)$ be the $m$-dimensional volumes of the union and common intersection of the closed balls with centers $c_i(t)$ and radii $\sqrt{r_i^2+s}$.

For every fixed $s>0$, both derivatives in the radius parameter exist throughout the motion. The function $t\mapsto\partial_s U_m(t;s)$ is nondecreasing, and $t\mapsto\partial_s I_m(t;s)$ is nonincreasing. These comparisons concern the derivatives in the radius parameter, not the derivatives in time.

## Depends on

- [Euclidean volume](../../../not-yet-classified/symmetric-mahler-volume-bound/euclidean-volume.md), the pairwise distances along an analytic motion, and the common squared-radius increment.

## Expansion

- State the volume-variation formula of §5, Theorem 2, for the union and the common intersection. It expresses the time derivative using the measures of shared truncated walls of the nearest and farthest weighted Voronoi cells and the rates of change of the pairwise distances.
- Separate the common squared-radius variation in §6, Lemma 5. Adding the same amount to all squared radii leaves the untruncated power cells fixed at each time. The wall measures are nondecreasing as the truncating radii grow.
- Make the regular-parameter argument in §6, Lemma 6, explicit: the joint analyticity off the exceptional set allows the mixed derivatives to be interchanged there. Continuity of the radius derivatives extends the resulting monotonicity to all positive values of the radius parameter.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://doi.org/10.1515/crll.2002.101), J. reine angew. Math. 553 (2002), 221–236, §5, Theorem 2, and §6, Lemmas 5–6. The statement above uses the monotonicity conclusion in the pairwise-distinct case.
