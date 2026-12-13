# Schmeidler's Choquet expected utility theorem

Requiring independence only among comonotonic acts is equivalent to ranking acts by the Choquet integral of utility with respect to a unique capacity, and uncertainty aversion corresponds to convexity of that capacity.

**Setting.** Let $S$, $\Sigma$, $X$, $\Delta(X)$, $\mathcal{F}$, affine utilities $U\colon \Delta(X) \to \mathbb{R}$, and the axioms weak order, monotonicity, Archimedean continuity and nondegeneracy be as in the Anscombe–Aumann model, and let capacities, convexity of a capacity and the Choquet integral be as defined for capacities. Two acts $f, g$ are *comonotonic* if there are no $s, t \in S$ with $f(s) \succ f(t)$ and $g(t) \succ g(s)$, comparing constant acts. A relation $\succsim$ on $\mathcal{F}$ satisfies *comonotonic independence* if for all pairwise comonotonic $f, g, h \in \mathcal{F}$ and every $\alpha \in (0,1)$, $f \succ g$ implies $\alpha f + (1-\alpha) h \succ \alpha g + (1-\alpha) h$. An act $f\colon S \to \Delta(X)$ is *$\Sigma$-measurable* if $\{s : f(s) \succ p\}$ and $\{s : f(s) \succsim p\}$ belong to $\Sigma$ for every $p \in \Delta(X)$, and *bounded* if $p \succsim f(s) \succsim q$ for all $s$, for some $p, q \in \Delta(X)$; $L(\succsim)$ is the set of bounded $\Sigma$-measurable acts, which contains $\mathcal{F}$ and is closed under mixtures. A relation $\succsim$ on $L(\succsim)$ *reveals uncertainty aversion* if for all $f, g, h \in L(\succsim)$ and every $\alpha \in [0,1]$, $f \succsim h$ and $g \succsim h$ imply $\alpha f + (1-\alpha) g \succsim h$.

**Theorem (Schmeidler 1989).** Let $\succsim$ be a relation on $\mathcal{F}$.

1. $\succsim$ satisfies weak order, comonotonic independence, Archimedean continuity, monotonicity and nondegeneracy if and only if there exist a nonconstant affine $U\colon \Delta(X) \to \mathbb{R}$ and a capacity $\nu$ on $(S, \Sigma)$ such that for all $f, g \in \mathcal{F}$:

    $$f \succsim g \iff \int U \circ f\,d\nu \ge \int U \circ g\,d\nu.$$

    In that case $\nu$ is unique and $U$ is unique up to a positive affine transformation.
2. If $\succsim$ satisfies the conditions of part 1, it has a unique extension to $L(\succsim)$ that satisfies the same conditions there, the extension is represented by $f \mapsto \int U \circ f\,d\nu$ with the same $U$ and $\nu$, and the extension reveals uncertainty aversion if and only if $\nu$ is convex.

## Depends on

- [Anscombe–Aumann acts and the ambiguity model](../anscombe-aumann-expected-utility/anscombe-aumann-acts-and-ambiguity-model.md)
- [Capacities and the Choquet integral](choquet-capacity-and-integral.md)

## Proof depends on

- [Herstein–Milnor mixture-space theorem](../../von-neumann-morgenstern-expected-utility-theorem/herstein-milnor-mixture-space-theorem.md)

## Expansion

- Bridging to Herstein–Milnor: on any convex set where Archimedean continuity and independence hold, derive mixture continuity and preservation of indifference under $\tfrac12$-mixing before applying the mixture-space theorem.
- Obtain $U$ from the mixture-space theorem on constant acts, and on the convex hull of each act and the constant acts, whose elements are pairwise comonotonic, apply the mixture-space theorem to get an affine representation agreeing with $U$ on constants.
- Glue these representations into a functional $I$ on simple $\Sigma$-measurable functions that is monotone and additive on comonotonic pairs, and show that such a functional is the Choquet integral with respect to $\nu(A) = I(\mathbf{1}_A)$.
- For part 2, extend $I$ by sup-norm continuity to bounded $\Sigma$-measurable functions, and show that uncertainty aversion is equivalent to quasiconcavity of the extended functional, which is equivalent to convexity of $\nu$.

## Sources

- David Schmeidler, "Subjective Probability and Expected Utility without Additivity", *Econometrica* 57(3):571–587, 1989, [doi:10.2307/1911053](https://doi.org/10.2307/1911053), Section 3: Theorem, pp. 578–580 (part 1); Corollary, p. 581 (the extension to $L(\succsim)$); Proposition, pp. 582–583, equivalence of conditions (i) and (ix) (part 2).
