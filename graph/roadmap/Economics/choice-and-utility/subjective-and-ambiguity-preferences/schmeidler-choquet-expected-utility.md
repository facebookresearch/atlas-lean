# Schmeidler's Choquet expected utility theorem

Requiring independence only among comonotonic acts is equivalent to ranking acts by the Choquet integral of utility with respect to a unique capacity.

**Setting.** Let $S$, $\Sigma$, $X$, $\Delta(X)$, $\mathcal{F}$, affine utilities $U\colon \Delta(X) \to \mathbb{R}$, and the axioms weak order, monotonicity, Archimedean continuity, nondegeneracy and uncertainty aversion be as in the Anscombe–Aumann model, and let capacities, convexity of a capacity and the Choquet integral be as defined for capacities. Two acts $f, g \in \mathcal{F}$ are *comonotonic* if there are no $s, t \in S$ with $f(s) \succ f(t)$ and $g(t) \succ g(s)$, comparing constant acts. A relation $\succsim$ on $\mathcal{F}$ satisfies *comonotonic independence* if for all pairwise comonotonic $f, g, h \in \mathcal{F}$ and every $\alpha \in (0,1)$, $f \succ g$ implies $\alpha f + (1-\alpha) h \succ \alpha g + (1-\alpha) h$.

**Theorem (Schmeidler 1989).** Let $\succsim$ be a relation on $\mathcal{F}$.

1. $\succsim$ satisfies weak order, comonotonic independence, Archimedean continuity, monotonicity and nondegeneracy if and only if there exist a nonconstant affine $U\colon \Delta(X) \to \mathbb{R}$ and a capacity $\nu$ on $(S, \Sigma)$ such that for all $f, g \in \mathcal{F}$:

    $$f \succsim g \iff \int U \circ f\,d\nu \ge \int U \circ g\,d\nu.$$

    In that case $\nu$ is unique and $U$ is unique up to a positive affine transformation.
2. A relation with such a representation satisfies uncertainty aversion if and only if $\nu$ is convex.

## Depends on

- [Anscombe–Aumann acts and the ambiguity model](anscombe-aumann-acts-and-ambiguity-model.md)
- [Capacities and the Choquet integral](choquet-capacity-and-integral.md)

## Proof depends on

- [Anscombe–Aumann acts and the ambiguity model](anscombe-aumann-acts-and-ambiguity-model.md)
- [Capacities and the Choquet integral](choquet-capacity-and-integral.md)
- [Expected-utility theorem with closed mixture contours for a bundled preference](../von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio-2-2.md)

## Expansion

- Obtain $U$ from the von Neumann–Morgenstern theorem on constant acts, and on each maximal comonotonic cone of acts apply the mixture-space theorem to get an affine representation agreeing with $U$ on constants.
- Glue the cone-wise representations into a functional $I$ on $B_0(\Sigma)$ that is monotone and additive on comonotonic pairs, and show that such a functional is the Choquet integral with respect to $\nu(A) = I(\mathbf{1}_A)$.
- For part 2, show that convexity of $\nu$ is equivalent to superadditivity of the Choquet integral, and that superadditivity is equivalent to uncertainty aversion.

## Sources

- David Schmeidler, "Subjective Probability and Expected Utility without Additivity", *Econometrica* 57(3):571–587, 1989, [doi:10.2307/1911053](https://doi.org/10.2307/1911053).
