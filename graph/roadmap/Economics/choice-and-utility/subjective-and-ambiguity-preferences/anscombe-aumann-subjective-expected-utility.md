# Anscombe–Aumann subjective expected utility theorem

On acts that pay off in objective lotteries, independence together with the basic axioms is equivalent to subjective expected utility with a unique prior.

**Setting.** Let $S$, $\Sigma$, $X$, $\Delta(X)$, the act space $\mathcal{F}$ with its mixtures, $\Delta(\Sigma)$, affine utilities $U\colon \Delta(X) \to \mathbb{R}$ and the axioms weak order, monotonicity, Archimedean continuity and nondegeneracy be as in the Anscombe–Aumann model. A relation $\succsim$ on $\mathcal{F}$ satisfies *independence* if for all $f, g, h \in \mathcal{F}$ and every $\alpha \in (0,1]$:

$$f \succsim g \iff \alpha f + (1-\alpha) h \succsim \alpha g + (1-\alpha) h.$$

**Theorem (Anscombe–Aumann 1963).** A relation $\succsim$ on $\mathcal{F}$ satisfies weak order, independence, Archimedean continuity, monotonicity and nondegeneracy if and only if there exist a nonconstant affine $U\colon \Delta(X) \to \mathbb{R}$ and a finitely additive probability $P \in \Delta(\Sigma)$ such that for all $f, g \in \mathcal{F}$:

$$f \succsim g \iff \int U \circ f\,dP \ge \int U \circ g\,dP.$$

In that case $P$ is unique and $U$ is unique up to a positive affine transformation.

The statement above is the standard formulation on an arbitrary algebra of events; Anscombe and Aumann proved it for finitely many states.

## Depends on

- [Anscombe–Aumann acts and the ambiguity model](anscombe-aumann-acts-and-ambiguity-model.md)
- [Rational preference relation](../preference-relations-and-choice/preference.md)

## Proof depends on

- [Anscombe–Aumann acts and the ambiguity model](anscombe-aumann-acts-and-ambiguity-model.md)
- [Expected-utility theorem with closed mixture contours for a bundled preference](../von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio-2-2.md)

## Expansion

- Apply the von Neumann–Morgenstern theorem on the mixture space $\mathcal{F}$ to get an affine $V\colon \mathcal{F} \to \mathbb{R}$ representing $\succsim$, and let $U$ be its restriction to constant acts.
- Use monotonicity and independence to show $V(f) = I(U \circ f)$ for a monotone, additive, normalized functional $I$ on $\{U \circ f : f \in \mathcal{F}\}$.
- Extend $I$ to a positive normalized linear functional on $B_0(\Sigma)$ and read off $P(A) = I(\mathbf{1}_A)$; uniqueness follows from uniqueness of affine representations.

## Sources

- F. J. Anscombe and R. J. Aumann, "A Definition of Subjective Probability", *The Annals of Mathematical Statistics* 34(1):199–205, 1963, [doi:10.1214/aoms/1177704255](https://doi.org/10.1214/aoms/1177704255).
