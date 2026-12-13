# Variational preferences representation theorem

Weakening certainty independence to invariance under changes of the constant act in a mixture characterizes preferences that minimize expected utility plus a convex cost of priors.

**Setting.** Let $S$, $\Sigma$, $X$, $\Delta(X)$, $\mathcal{F}$, $\Delta(\Sigma)$ with its weak\* topology, affine utilities $U\colon \Delta(X) \to \mathbb{R}$, and the axioms weak order, monotonicity, nondegeneracy and uncertainty aversion be as in the Anscombe–Aumann model. A relation $\succsim$ on $\mathcal{F}$ satisfies

- *weak certainty independence* if for all $f, g \in \mathcal{F}$, all constant acts $h, h'$ and every $\alpha \in (0,1)$: $\alpha f + (1-\alpha) h \succsim \alpha g + (1-\alpha) h$ implies $\alpha f + (1-\alpha) h' \succsim \alpha g + (1-\alpha) h'$;
- *mixture continuity* if for all $f, g, h \in \mathcal{F}$ the sets $\{\alpha \in [0,1] : \alpha f + (1-\alpha) g \succsim h\}$ and $\{\alpha \in [0,1] : h \succsim \alpha f + (1-\alpha) g\}$ are closed.

A function $c\colon \Delta(\Sigma) \to [0, \infty]$ is *grounded* if $\inf_{P \in \Delta(\Sigma)} c(P) = 0$.

**Theorem (Maccheroni–Marinacci–Rustichini 2006).** A relation $\succsim$ on $\mathcal{F}$ satisfies weak order, weak certainty independence, mixture continuity, monotonicity, uncertainty aversion and nondegeneracy if and only if there exist a nonconstant affine $U\colon \Delta(X) \to \mathbb{R}$ and a grounded, convex, weak\*-lower semicontinuous function $c\colon \Delta(\Sigma) \to [0, \infty]$ such that for all $f, g \in \mathcal{F}$:

$$f \succsim g \iff \min_{P \in \Delta(\Sigma)} \Big( \int U \circ f\,dP + c(P) \Big) \ge \min_{P \in \Delta(\Sigma)} \Big( \int U \circ g\,dP + c(P) \Big).$$

In that case $U$ is unique up to a positive affine transformation.

## Depends on

- [Anscombe–Aumann acts and the ambiguity model](../anscombe-aumann-expected-utility/anscombe-aumann-acts-and-ambiguity-model.md)
- [Rational preference relation](../../preference-relations-and-choice/preference.md)

## Proof depends on

- [Herstein–Milnor mixture-space theorem](../../von-neumann-morgenstern-expected-utility-theorem/herstein-milnor-mixture-space-theorem.md)
- [Hahn–Banach extension of a linear functional dominated by a sublinear functional](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-real-sublinear.md)

## Expansion

- Obtain $U$ on constant acts from the mixture-space theorem and certainty equivalents $x_f \sim f$; show that $I(U \circ f) = U(x_f)$ defines a monotone, constant-additive (a niveloid) and, by uncertainty aversion, concave functional on $B_0(\Sigma)$.
- Prove the duality $I(\varphi) = \min_{P} \big( \int \varphi\,dP + c(P) \big)$ with $c(P) = \sup_{\psi} \big( I(\psi) - \int \psi\,dP \big)$ for concave niveloids, by separating hypographs with the Hahn–Banach theorem, and check that this $c$ is grounded, convex and weak\*-lower semicontinuous.
- Check the converse direction and the uniqueness of $U$ directly from the formula.

## Sources

- Fabio Maccheroni, Massimo Marinacci, and Aldo Rustichini, "Ambiguity Aversion, Robustness, and the Variational Representation of Preferences", *Econometrica* 74(6):1447–1498, 2006, [doi:10.1111/j.1468-0262.2006.00716.x](https://doi.org/10.1111/j.1468-0262.2006.00716.x), Theorem 3.
