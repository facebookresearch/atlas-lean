# Asymptotic count of binary perfect phylogenies

This page asks how fast the number of rooted binary perfect phylogenies grows as the sample size grows.

A *rooted binary perfect phylogeny* with sample size $s$ is a rooted binary unlabeled tree with $n \le s$ leaves together with an assignment of a positive integer to each leaf, the integers summing to $s$; the integer at a leaf counts indistinguishable sampled lineages carrying the same haplotype. Two perfect phylogenies are identified if they differ by swapping the two subtrees at a node. Let $b_s$ be the number of rooted binary perfect phylogenies with sample size $s$ (summing over all $n$). Let $B(z) = \sum_{s \ge 1} b_s z^s$ be its generating function, and let $B'$ be its derivative. Let $r$ be the positive real solution, with $r < 1/3$, of $\tfrac12 + \tfrac12 B(r^2) + \frac{r}{1-r} = 1$. Let $\gamma = \sqrt{2r\left[r\,B'(r^2) + \frac{1}{(1-r)^2}\right]}$. Write $a_s \sim c_s$ when $a_s / c_s \to 1$ as $s \to \infty$.

**Theorem.** As $s \to \infty$,

$$b_s \sim \frac{\gamma}{2\sqrt{\pi}}\left(\frac1r\right)^{s} s^{-3/2} \approx 0.3519 \cdot (3.2599)^s\, s^{-3/2}, \qquad \gamma \approx 1.2476,\ r \approx 0.3068.$$

## Expansion

Treating $B(z^2)$ as analytic on a larger disk turns the functional equation for $B$ (see [Binary perfect phylogeny generating function](binary-perfect-phylogeny-generating-function.md)) into a quadratic in $B(z)$ with a square-root singularity at $z = r$; singularity analysis then gives the $s^{-3/2}$ law.

*Remark.* Together with [Asymptotic count of binary unlabeled trees](asymptotic-count-of-binary-unlabeled-trees.md), this shows that $b_s$ grows faster than the Wedderburn–Etherington count $\approx 0.3188\,(2.4833)^s s^{-3/2}$ of rooted binary unlabeled trees with $s$ leaves.

## Sources

- Chloe E. Shiff and Noah A. Rosenberg, "Enumeration of rooted binary perfect phylogenies", Discrete Applied Mathematics 380 (2026), 538–561, <https://doi.org/10.1016/j.dam.2025.10.053>; numbering as in arXiv:2410.14915: Theorem 5 (Section 3).
