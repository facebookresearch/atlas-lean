# Gilboa–Schmeidler maxmin expected utility theorem

Weakening independence to mixtures with constant acts and adding uncertainty aversion yields preferences that evaluate an act by its worst expected utility over a closed convex set of priors.

**Setting.** Let $S$, $\Sigma$, $X$, $\Delta(X)$, $\mathcal{F}$, $\Delta(\Sigma)$ with its weak\* topology, affine utilities $U\colon \Delta(X) \to \mathbb{R}$, and the axioms weak order, monotonicity, Archimedean continuity, nondegeneracy and uncertainty aversion be as in the Anscombe–Aumann model. A relation $\succsim$ on $\mathcal{F}$ satisfies *certainty independence* if for all $f, g \in \mathcal{F}$, every constant act $h$, and every $\alpha \in (0,1)$:

$$f \succ g \iff \alpha f + (1-\alpha) h \succ \alpha g + (1-\alpha) h.$$

**Theorem (Gilboa–Schmeidler 1989).** A relation $\succsim$ on $\mathcal{F}$ satisfies weak order, certainty independence, Archimedean continuity, monotonicity, uncertainty aversion and nondegeneracy if and only if there exist a nonconstant affine $U\colon \Delta(X) \to \mathbb{R}$ and a nonempty, convex, weak\*-closed set $C \subseteq \Delta(\Sigma)$ such that for all $f, g \in \mathcal{F}$:

$$f \succsim g \iff \min_{P \in C} \int U \circ f\,dP \ge \min_{P \in C} \int U \circ g\,dP.$$

In that case $C$ is unique and $U$ is unique up to a positive affine transformation. The minima exist because $C$ is weak\*-compact and $P \mapsto \int U \circ f\,dP$ is weak\*-continuous.

## Depends on

- [Anscombe–Aumann acts and the ambiguity model](../anscombe-aumann-expected-utility/anscombe-aumann-acts-and-ambiguity-model.md)
- [Rational preference relation](../../preference-relations-and-choice/preference.md)

## Proof depends on

- [Herstein–Milnor mixture-space theorem](../../von-neumann-morgenstern-expected-utility-theorem/herstein-milnor-mixture-space-theorem.md)
- [Hahn–Banach extension of a linear functional dominated by a sublinear functional](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-real-sublinear.md)

## Expansion

- Bridging to Herstein–Milnor: on any convex set where Archimedean continuity and independence hold, derive mixture continuity and preservation of indifference under $\tfrac12$-mixing before applying the mixture-space theorem.
- Restrict $\succsim$ to constant acts and apply the mixture-space theorem to obtain $U$; normalize so that $U(\Delta(X))$ contains $[-1, 1]$.
- Define $I(U \circ f)$ as the utility of a constant act indifferent to $f$, and show that $I$ extends to a monotone, positively homogeneous, constant-additive, superadditive functional on $B_0(\Sigma)$.
- For each $\varphi \in B_0(\Sigma)$ separate with the Hahn–Banach theorem to get a finitely additive $P$ with $\int \varphi\,dP = I(\varphi)$ and $\int \psi\,dP \ge I(\psi)$ for all $\psi$; take $C$ to be the weak\*-closed convex set of all such $P$ and prove uniqueness by separation.

## Sources

- Itzhak Gilboa and David Schmeidler, *Maxmin expected utility with non-unique prior*, *Journal of Mathematical Economics* 18(2):141–153, 1989, [doi:10.1016/0304-4068(89)90018-9](https://doi.org/10.1016/0304-4068(89)90018-9), Section 2, axioms A.1–A.6, p. 144, and Theorem 1, p. 145; proof in Section 3 (not read; unverified).
