# ETR-INV reduces to the art gallery problem

Take an instance $\Phi$ of [ETR-INV](../../../../TheoryOfComputation/completeness-other-classes/existential-theory-of-the-reals/the-problem-etr-inv.md) in the variables $x_1, \dots, x_n$ with $n \ge 1$, having $k_1$ equations of the form $x + y = z$ and $k_2$ equations of the form $x \cdot y = 1$, and let $g(\Phi) = 58n + 20k_1 + 5k_2$. There is a polygon $P(\Phi)$, in the sense of [the art gallery problem](the-art-gallery-problem.md), whose corners have rational coordinates that can be computed from $\Phi$ in polynomial time, and there are rational numbers $d_1, \dots, d_n$, such that:

1. every guard set of $P(\Phi)$ has at least $g(\Phi)$ points;
2. for every $x = (x_1, \dots, x_n) \in [1/2, 2]^n$, $x$ solves $\Phi$ exactly when some guard set of $P(\Phi)$ with $g(\Phi)$ points contains the points $(x_1 + d_1, 0), \dots, (x_n + d_n, 0)$;
3. every guard set of $P(\Phi)$ with $g(\Phi)$ points contains the points $(x_1 + d_1, 0), \dots, (x_n + d_n, 0)$ for some solution $x$ of $\Phi$.

In particular, $\Phi$ is solvable exactly when $P(\Phi)$ can be guarded by $g(\Phi)$ points, and in that case the optimal guard sets of $P(\Phi)$ are precisely its guard sets with $g(\Phi)$ points.

## Expansion

Pages needed: the two forcing lemmas; nooks, umbras and copying between guard segments; the bottom wall with its pockets and spikes; the corridors and the copying they achieve; the addition, orientation and inversion gadgets with their guard counts; and the assembled polygon, with the count of guards and the size of its coordinates.

## Depends on

- [The problem ETR-INV](../../../../TheoryOfComputation/completeness-other-classes/existential-theory-of-the-reals/the-problem-etr-inv.md)
- [The art gallery problem](the-art-gallery-problem.md)

## Proof depends on

None.

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, Journal of the ACM 69(1) (2022), 1–70, doi:[10.1145/3486220](https://doi.org/10.1145/3486220) (not read; unverified), and in Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 65–73, doi:[10.1145/3188745.3188868](https://doi.org/10.1145/3188745.3188868) (not read; unverified); read in the full version arXiv:1704.06969v4, whose numbering and pages are used: Theorem 45 and its proof, §4.14, pp. 56–57, including the facts that every guard set has at least $g(\Phi)$ guards and that in a guard set with $g(\Phi)$ points every guard segment carries one guard, those on $s_1, \dots, s_n$ giving a solution; the values represented by guards on guard segments, §4.2, p. 16; Lemmas 13 and 14, pp. 18–19; Definitions 15 to 20 and Lemmas 18 and 19, pp. 20–23; the bottom wall and Lemma 22, §4.8, pp. 24–26; the corridors, §4.9, pp. 26–41; the addition gadgets, Lemmas 35 and 38, pp. 41–50; the orientation gadgets, Lemma 39, pp. 51–52; and the inversion gadget, Lemma 44, pp. 52–55. <https://arxiv.org/abs/1704.06969v4>
