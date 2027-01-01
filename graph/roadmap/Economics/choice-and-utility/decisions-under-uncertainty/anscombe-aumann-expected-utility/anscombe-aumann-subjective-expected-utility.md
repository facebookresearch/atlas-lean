# Anscombe–Aumann subjective expected utility theorem

On acts that pay off in objective lotteries, independence together with the basic axioms is equivalent to subjective expected utility with a unique finitely additive prior.

**Setting.** Let $S$, $\Sigma$, $X$, $\Delta(X)$, the act space $\mathcal{F}$ with its mixtures, $\Delta(\Sigma)$, affine utilities $U\colon \Delta(X) \to \mathbb{R}$ and the axioms weak order, monotonicity, Archimedean continuity and nondegeneracy be as in the Anscombe–Aumann model. A relation $\succsim$ on $\mathcal{F}$ satisfies *independence* if for all $f, g, h \in \mathcal{F}$ and every $\alpha \in (0,1)$, $f \succ g$ implies $\alpha f + (1-\alpha) h \succ \alpha g + (1-\alpha) h$.

**Theorem (Anscombe–Aumann theorem, in the form of Schmeidler 1989).** A relation $\succsim$ on $\mathcal{F}$ satisfies weak order, independence, Archimedean continuity, monotonicity and nondegeneracy if and only if there exist a nonconstant affine $U\colon \Delta(X) \to \mathbb{R}$ and a finitely additive probability $P \in \Delta(\Sigma)$ such that for all $f, g \in \mathcal{F}$:

$$f \succsim g \iff \int U \circ f\,dP \ge \int U \circ g\,dP.$$

In that case $P$ is unique and $U$ is unique up to a positive affine transformation.

## Depends on

- [Anscombe–Aumann acts and the ambiguity model](anscombe-aumann-acts-and-ambiguity-model.md)
- [Rational preference relation](../../preference-relations-and-choice/preference.md)

## Proof depends on

- [Herstein–Milnor mixture-space theorem](../../von-neumann-morgenstern-expected-utility-theorem/herstein-milnor-mixture-space-theorem.md)

## Expansion

- Bridging to Herstein–Milnor: on any convex set where weak order, Archimedean continuity and independence hold, derive mixture continuity and preservation of indifference under $\tfrac12$-mixing before applying the mixture-space theorem.
- Apply the mixture-space theorem on the convex set $\mathcal{F}$ to get an affine $V\colon \mathcal{F} \to \mathbb{R}$ representing $\succsim$, and let $U$ be its restriction to constant acts.
- Use monotonicity and independence to show $V(f) = I(U \circ f)$ for a monotone, additive, normalized functional $I$ on $\{U \circ f : f \in \mathcal{F}\}$.
- Extend $I$ to a positive normalized linear functional on $B_0(\Sigma)$ and read off $P(A) = I(\mathbf{1}_A)$; uniqueness follows from uniqueness of affine representations.

## Sources

- David Schmeidler, *Subjective Probability and Expected Utility without Additivity*, *Econometrica* 57(3):571–587, 1989, [doi:10.2307/1911053](https://doi.org/10.2307/1911053), Section 2, Anscombe–Aumann Theorem, p. 578 (this statement on an arbitrary algebra $\Sigma$ and the simple acts $L_0$, with strict monotonicity, which is equivalent to monotonicity on $L_0$ by the Observation on p. 576); Section 3, Theorem, pp. 578–580, and Remark 3, p. 582 (under the conditions of that Theorem the capacity is additive if and only if independence holds) (not read; unverified).
- F. J. Anscombe and R. J. Aumann, *A Definition of Subjective Probability*, *The Annals of Mathematical Statistics* 34(1):199–205, 1963, [doi:10.1214/aoms/1177704255](https://doi.org/10.1214/aoms/1177704255), Section 4, Theorem, p. 202 (a horse race with finitely many outcomes).
- Itzhak Gilboa and Massimo Marinacci, *Ambiguity and the Bayesian Paradigm*, survey, full version of April 2011 (an abridged version appears in D. Acemoglu, M. Arellano, and E. Dekel (eds.), *Advances in Economics and Econometrics: Tenth World Congress*, Vol. I, Cambridge University Press, 2013), [author's copy](https://itzhakgilboa.weebly.com/uploads/8/3/6/3/8363317/gilboa_marinacci_ambiguity_and_the_bayesian_paradigm_full_version.pdf), Section 3.1 (axioms AA.1–AA.5, with independence AA.3, and Theorem 1: the subjective expected utility representation on the simple acts over an algebra, with $P$ unique and $u$ unique up to a positive affine transformation; footnote 28 in Section 2.2: probabilities are not assumed countably additive).
