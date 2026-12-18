# Variational preferences representation theorem

Under the remaining axioms, weakening certainty independence to invariance under changes of the constant act in a mixture characterizes preferences that minimize expected utility plus a convex cost of priors.

**Setting.** Let $S$, $\Sigma$, $X$, $\Delta(X)$, $\mathcal{F}$, $\Delta(\Sigma)$ with its weak\* topology, affine utilities $U\colon \Delta(X) \to \mathbb{R}$, and the axioms weak order, monotonicity, nondegeneracy and uncertainty aversion be as in the Anscombe–Aumann model. A relation $\succsim$ on $\mathcal{F}$ satisfies

- *weak certainty independence* if for all $f, g \in \mathcal{F}$, all constant acts $h, h'$ and every $\alpha \in (0,1)$: $\alpha f + (1-\alpha) h \succsim \alpha g + (1-\alpha) h$ implies $\alpha f + (1-\alpha) h' \succsim \alpha g + (1-\alpha) h'$;
- *mixture continuity* if for all $f, g, h \in \mathcal{F}$ the sets $\{\alpha \in [0,1] : \alpha f + (1-\alpha) g \succsim h\}$ and $\{\alpha \in [0,1] : h \succsim \alpha f + (1-\alpha) g\}$ are closed.

A function $c\colon \Delta(\Sigma) \to [0, \infty]$ is *grounded* if $\inf_{P \in \Delta(\Sigma)} c(P) = 0$. For a set $K \subseteq \mathbb{R}$, $B_0(\Sigma, K)$ denotes the set of functions in $B_0(\Sigma)$ with values in $K$; for a nonconstant affine $U$, $K = U(\Delta(X))$ is a nondegenerate interval and $B_0(\Sigma, K) = \{U \circ f : f \in \mathcal{F}\}$ is the set of utility profiles of acts.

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

- Obtain $U$ on constant acts from the mixture-space theorem, using weak certainty independence to show that $\tfrac12$-mixing preserves indifference among constant acts, and rescale it so that $K = U(\Delta(X))$ contains $[-1, 1]$; by monotonicity and mixture continuity every act $f$ has a certainty equivalent $x_f \in \Delta(X)$ with $x_f \sim f$ (Ball 2024, Section 3, Lemma 1).
- The formula $I(U \circ f) = U(x_f)$ defines $I$ only on the utility profiles of acts, that is, on $B_0(\Sigma, K)$, which in general is a proper subset of $B_0(\Sigma)$ (for example, it contains no constant above $\sup K$ when $K$ is bounded above). Show that $I\colon B_0(\Sigma, K) \to \mathbb{R}$ is well defined by monotonicity, normalized ($I(k) = k$ for constants $k \in K$), monotone, mixture continuous, vertically invariant ($I(\alpha\varphi + (1-\alpha)k) = I(\alpha\varphi) + (1-\alpha)k$ for $k \in K$ and $\alpha \in (0,1)$) and, by uncertainty aversion, concave (Ball 2024, Section 3, Lemma 2).
- Prove the duality on $B_0(\Sigma, K)$ itself, with no extension of $I$ beyond this domain: set $c(P) = \sup_{\psi \in B_0(\Sigma, K)} \big( I(\psi) - \int \psi\,dP \big)$ and show $I(\varphi) = \min_{P \in \Delta(\Sigma)} \big( \int \varphi\,dP + c(P) \big)$ for every $\varphi \in B_0(\Sigma, K)$. For $\varphi$ with values in the interior of $K$, the Hahn–Banach theorem gives a linear functional on $B_0(\Sigma)$ that supports the concave $I$ at $\varphi$; monotonicity of $I$ makes it positive and vertical invariance makes it normalized, so it is integration against some $P_\varphi \in \Delta(\Sigma)$, which attains the minimum. For general $\varphi \in B_0(\Sigma, K)$, compare with $t\varphi$ and let $t \uparrow 1$ using mixture continuity. As a supremum of weak\*-continuous affine functions of $P$, $c$ is convex and weak\*-lower semicontinuous; $c \ge 0$ because $0 \in K$ and $I(0) = 0$, and the formula at $\varphi = 0$ makes $c$ grounded (Ball 2024, Section 3, Lemma 3).
- Check the converse direction and the uniqueness of $U$ directly from the formula.

## Sources

- Fabio Maccheroni, Massimo Marinacci, and Aldo Rustichini, *Ambiguity Aversion, Robustness, and the Variational Representation of Preferences*, *Econometrica* 74(6):1447–1498, 2006, [doi:10.1111/j.1468-0262.2006.00716.x](https://doi.org/10.1111/j.1468-0262.2006.00716.x), Theorem 3 and Lemma 28 (not read; unverified).
- Itzhak Gilboa and Massimo Marinacci, *Ambiguity and the Bayesian Paradigm*, survey, full version of April 2011 (an abridged version appears in D. Acemoglu, M. Arellano, and E. Dekel (eds.), *Advances in Economics and Econometrics: Tenth World Congress*, Vol. I, Cambridge University Press, 2013), [author's copy](https://itzhakgilboa.weebly.com/uploads/8/3/6/3/8363317/gilboa_marinacci_ambiguity_and_the_bayesian_paradigm_full_version.pdf), Section 3.6 (weak C-independence MMR.3, Lemma 13, and Theorem 14: the variational representation with a grounded, convex, lower semicontinuous $c$ in the case that $u$ is unbounded, axiom AA.7, where $c$ is unique and given by formula (30)). The statement above, which does not assume unbounded utility, rests on Maccheroni, Marinacci and Rustichini 2006.
- Ian Ball, *Simple Proofs of the Variational and Multiple Priors Representations*, arXiv preprint, version 3, 2024, [arXiv:2312.06107](https://arxiv.org/abs/2312.06107), Section 1 (Theorem 1, the variational representation in the setting of Maccheroni, Marinacci and Rustichini) and Section 3 (Lemma 1, the affine utility with range containing $[-1, 1]$; Lemma 2, properties of $I$ on the utility profiles $B_0(u(X))$; Lemma 3, the duality on $B_0(K)$ for a convex $K \supseteq [-1, 1]$ through the Hahn–Banach theorem).
