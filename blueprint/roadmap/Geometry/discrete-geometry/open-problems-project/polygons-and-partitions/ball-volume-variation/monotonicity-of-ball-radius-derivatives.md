# Monotonicity of ball radius derivatives under analytic expansion

Let $m\ge 2$ and $N\ge 1$. Let $c(t)=(c_i(t))_{i=1}^N$ be a real-analytic motion of centers in $\mathbb R^m$ on $0\le t\le 1$. Assume the centers are pairwise distinct throughout the motion and every distance $\|c_i(t)-c_j(t)\|$ is nondecreasing in $t$. Fix positive, time-independent base radii $r_i$. Let $U_m(t;s)$ and $I_m(t;s)$ be the union and common-intersection volumes with the common squared-radius increment $s>0$.

For every fixed $s>0$, both radius partial derivatives exist throughout the motion, and $t\mapsto\partial_s U_m(t;s)$ is nondecreasing while $t\mapsto\partial_s I_m(t;s)$ is nonincreasing. These are comparisons of the radius derivatives, not of the time derivatives.

## Depends on

- [Ball volumes with a common squared-radius increment](ball-volumes-with-common-squared-radius-increment.md).

## Proof depends on

- [Regularity under common squared-radius variation](regularity-under-squared-radius-variation.md), for continuity of the radius partials and the fixed cells at each time.
- [Time variation of a moving-ball union](time-variation-of-moving-ball-volumes.md) and [time variation of a moving-ball intersection](time-variation-of-moving-ball-intersection.md), for the wall sums differentiated in Lemma 6.
- [Interchanging partials of moving-ball volumes](interchanging-partials-of-moving-ball-volumes.md), on the region of joint analyticity only.
- [Nesting of Csikós’s walls under common squared-radius variation](nesting-of-csikos-walls.md), for the union sign; [nesting of truncated power walls](nesting-of-truncated-power-walls.md), for the intersection sign; and [monotonicity of measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md), for the wall-measure comparisons.

## Expansion

Record the mixed-partial wall formulas of Lemma 6, using Csikós’s strict-region closures for the union and settling the farthest-point wall convention at ties for the intersection. On the regular region, account for the union sign using nesting of Csikós’s walls, the intersection sign using farthest-point wall nesting, and the sign of the distance rates using the expansion hypothesis. Then justify the nearby choices of $s'$ for which a time slice has only finitely many exceptional times, the monotonicity on such a slice, and the passage to $s$ by continuity of the first partial derivatives. The monotonicity conclusion itself is not limited to the regular region.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, pp. 228–230, Lemma 5, the definition of $U$ and the conclusion and proof of Lemma 6, in the pairwise-distinct case. [arXiv:math/0108098v1](https://arxiv.org/pdf/math/0108098v1), §§5–6, pp. 7–8, has the same numbering for Theorem 2 and Lemmas 5–6; the statement and argument here follow the journal version.
