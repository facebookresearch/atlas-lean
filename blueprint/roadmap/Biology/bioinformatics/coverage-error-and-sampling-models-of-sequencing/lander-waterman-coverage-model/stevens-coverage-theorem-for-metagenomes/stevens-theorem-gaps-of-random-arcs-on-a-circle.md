# Stevens' theorem: gaps of random arcs on a circle

This page is about covering a circle with randomly placed arcs of equal length. It asks how many uncovered gaps the arcs leave, and how likely it is that they cover the whole circle.

Place $n \ge 1$ arcs, each of length $a \in (0, 1)$ (as a fraction of the circumference), on a circle of circumference $1$, with independent uniformly distributed starting points. Let $G$ be the number of uncovered gaps and $K = \min(n, \lfloor 1/a \rfloor)$, the largest number of arcs that fit without overlap. Here $\lfloor x \rfloor$ is the largest integer not above $x$, and $\binom{m}{j}$ is the binomial coefficient.

**Theorem.** For $g = 0, 1, \dots, K$

$$P(G = g) = \binom{n}{g} \sum_{k = g}^{K} (-1)^{k-g} \binom{n-g}{k-g} (1 - k a)^{n-1},$$

and in particular the circle is completely covered with probability

$$P(G = 0) = \sum_{k=0}^{K} (-1)^k \binom{n}{k} (1 - k a)^{n-1}.$$

## Expansion

Stevens' formula is inclusion–exclusion over the events that the $k$ chosen arcs are each followed by a gap: the probability that $k$ specified arcs all have uncovered space after them is $(1-ka)^{n-1}$.

## Sources

- M. C. Wendl, K. Kota, G. M. Weinstock, M. Mitreva, "Coverage theories for metagenomic DNA sequencing based on a generalization of Stevens' theorem", Journal of Mathematical Biology 67 (2013) 1141–1161, Section 2.1 (Generalization of Stevens' theorem; Stevens' theorem as the case p = 1 of Theorem 1) and Methods (Proof of Theorem 1, which conditions Stevens' theorem on the number of target reads), <https://doi.org/10.1007/s00285-012-0586-x> (PMC3795925).
- W. L. Stevens, "Solution to a geometrical problem in probability", Annals of Eugenics 9 (1939) 315–320, main result (the solution of the circle-covering problem), <https://doi.org/10.1111/j.1469-1809.1939.tb02216.x>.
