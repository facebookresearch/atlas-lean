# Zhang's theorem on successive minima

For a relatively semiample Hermitian line bundle $\overline{L}$ with smooth metric and ample generic fiber on a projective arithmetic variety $X$ of relative dimension $d$, the normalized height of $X$ is bounded above by the essential minimum $\mu_1 = \mu^{\mathrm{ess}}_{\overline{L}}(X)$ and below by the average $\frac{1}{d+1}\sum_{j=1}^{d+1} \mu_j$ of the successive minima.

**Theorem (Zhang, 1995, Theorem 5.2 and Corollary 5.7 (1) — Fundamental inequality for successive minima).** Let $X$ be an integral projective flat scheme over $\mathbb{Z}$ of relative dimension $d \ge 0$ (absolute dimension $d + 1$), and let $\overline{L}$ be a relatively semiample Hermitian line bundle on $X$ with smooth metric (in the sense of Zhang 1995, §5.1) whose generic fiber $L_{\mathbb{Q}}$ is ample (so $\deg_{L}(X_{\mathbb{Q}}) = c_1(L_{\mathbb{Q}})^d \cdot [X_{\mathbb{Q}}] > 0$). Let

$$
h_{\overline{L}}(X) := \widehat{\deg}\bigl(\hat{c}_1(\overline{L})^{d+1} \mid X\bigr)
$$

be the Arakelov height of $X$. Then the successive minima $\mu_1 \ge \mu_2 \ge \dots \ge \mu_{d+1}$ (where $\mu_1 = \mu^{\mathrm{ess}}_{\overline{L}}(X)$ and $\mu_{d+1} = \mu^{\inf}_{\overline{L}}(X)$) satisfy

$$
\mu^{\mathrm{ess}}_{\overline{L}}(X) \;\ge\; \frac{h_{\overline{L}}(X)}{(d + 1)\,\deg_L(X_{\mathbb{Q}})} \;\ge\; \frac{1}{d + 1}\sum_{j=1}^{d+1} \mu_j.
$$

In particular, when $\mu^{\inf}_{\overline{L}}(X) \ge 0$, $\mu^{\mathrm{ess}}_{\overline{L}}(X) = 0$ if and only if $h_{\overline{L}}(X) = 0$ (Zhang 1995, Corollary 5.7 (1)). The same inequality holds more generally for ample adelic metrics, i.e. uniform limits of model metrics from relatively ample models (Zhang, *Small points and adelic metrics*, Theorem 1.10).

## Expansion

The statement needs the following definitions:

- relative semiampleness of a metrized line bundle in Zhang's sense;
- the intermediate minima $\mu_j$ for $1 < j < d+1$, indexed by the codimension of excluded closed subsets of the generic fiber;
- heights of subvarieties for ample adelic metrics.

The proof requires:

- [Zhang's arithmetic ampleness theorem](../../../arakelov-geometry/arithmetic-positivity-and-volumes/arithmetic-ampleness-theorem.md) and construction of bases of small global sections via Minkowski's second theorem;
- [Arithmetic Hilbert–Samuel theorem](../../../arakelov-geometry/arithmetic-positivity-and-volumes/arithmetic-hilbert-samuel-theorem.md) for relatively semipositive Hermitian line bundles;
- the lower bound for point heights off the divisor of a nonzero small section;
- the comparison between the height of that divisor and the height of $X$ in terms of the section's sup norm;
- the comparison of $\mu_j$ on each horizontal component of the divisor with $\mu_{j+1}$ on $X$ for $1 \le j \le d$;
- continuity of normalized heights and successive minima under uniform approximation by model metrics.

## Depends on

- [Arithmetic varieties and hermitian vector bundles](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md),
  for Zhang's conventions on arithmetic varieties and smooth metrics
- [Essential minimum and absolute minimum of a subvariety](essential-minimum-of-a-subvariety.md)
- [Arithmetic Hilbert–Samuel theorem](../../../arakelov-geometry/arithmetic-positivity-and-volumes/arithmetic-hilbert-samuel-theorem.md)
- [Zhang's arithmetic ampleness theorem](../../../arakelov-geometry/arithmetic-positivity-and-volumes/arithmetic-ampleness-theorem.md)
- [Height of a cycle](../../../arakelov-geometry/arithmetic-intersection-theory/height-of-a-cycle.md)

## Proof depends on

- [Arithmetic degree and arithmetic intersection numbers](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md),
  for the divisor recursion on a generic resolution and the effect of constant metric rescaling on self-intersection
- [Minkowski's convex body theorem](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/minkowski-convex-body-theorem.md),
  for a nonzero lattice point in a symmetric convex body of volume greater than $2^r$ times
  the covolume in dimension $r$
- [Essential minimum and absolute minimum of a subvariety](essential-minimum-of-a-subvariety.md)
- [Arithmetic Hilbert–Samuel theorem](../../../arakelov-geometry/arithmetic-positivity-and-volumes/arithmetic-hilbert-samuel-theorem.md)
- [Zhang's arithmetic ampleness theorem](../../../arakelov-geometry/arithmetic-positivity-and-volumes/arithmetic-ampleness-theorem.md)
- [Bases of strictly small sections with a fixed twist](../../../arakelov-geometry/arithmetic-positivity-and-volumes/bases-of-strictly-small-sections.md)

## Sources

- Shou-Wu Zhang, *Positive line bundles on arithmetic varieties*, Journal of the American Mathematical Society 8 (1995), no. 1, 187–221, §5.1, Theorem 5.2, and Corollary 5.7, <https://doi.org/10.1090/S0894-0347-1995-1254133-7>.
- Shou-Wu Zhang, *Small points and adelic metrics*, Journal of Algebraic Geometry 4 (1995), no. 2, 281–300, Theorem 1.10.
- Enrico Bombieri and Walter Gubler, *Heights in Diophantine Geometry*, New Mathematical Monographs 4, Cambridge University Press, 2006, Chapter 4, <https://doi.org/10.1017/CBO9780511542879>.
