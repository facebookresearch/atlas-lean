# Goldman–Kearns teaching dimension

Goldman and Kearns introduced the teaching dimension, the worst-case size of a smallest set of labelled examples that singles out a target in a class, and related it to the VC dimension, the class size and membership queries.

**Theorem (Goldman–Kearns, 1995).** Let $C$ be a finite concept class over a finite domain $X$ with $|C| \ge 2$. A teaching set for $c \in C$ is a set $T \subseteq X$ such that $c$ is the only concept in $C$ that agrees with $c$ on $T$; the teaching dimension $\mathrm{TD}(C)$ is the maximum over $c \in C$ of the minimum size of a teaching set for $c$. Then $\mathrm{TD}(C) \le |C| - 1$ and $\mathrm{TD}(C) \le \mathrm{VC}(C) + |C| - 2^{\mathrm{VC}(C)}$, and these bounds are attained: for $X$ with $|X| = m \ge 2$ the class consisting of the empty concept and all singletons has VC dimension $1$ and teaching dimension $m$. Moreover every algorithm that exactly identifies every target in $C$ using membership queries alone must, for some target, query at least $\mathrm{TD}(C)$ points.

## Expansion

Each concept other than $c$ is eliminated by one example on which it disagrees with $c$, so a teaching set of size at most $|C| - 1$ exists. The sharper bound follows by fixing a shattered set $S$ of size $\mathrm{VC}(C)$, adding $S$ to the teaching set, which eliminates all concepts that differ from $c$ on $S$ (at least $2^{\mathrm{VC}(C)} - 1$ of them), and spending one example on each remaining concept. For the query bound, the set of points queried on target $c$ must be a teaching set for $c$, since otherwise another concept is consistent with all answers. The singleton example: teaching the empty concept requires a negative label on every point.

Key unstated prerequisites needed before this node is ready for formalization:

- Teaching sets and the teaching dimension of a finite concept class.
- VC dimension and shattered sets.

## Depends on

- [L* termination, correctness and query bound](l-termination-correctness-and-query-bound.md)

## Proof depends on

- [L* termination, correctness and query bound](l-termination-correctness-and-query-bound.md)
- [Angluin's tell-tale characterization of identifiability in the limit](../../language-generation-in-the-limit/angluin-tell-tale-characterization.md)

## Sources

- S. A. Goldman and M. J. Kearns, "On the complexity of teaching", Journal of Computer and System Sciences 50(1) (1995), 20–31, [doi:10.1006/jcss.1995.1003](https://doi.org/10.1006/jcss.1995.1003) (main theorem, stated in the abstract and introduction).
