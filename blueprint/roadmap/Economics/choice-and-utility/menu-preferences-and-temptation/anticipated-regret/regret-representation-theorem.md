# Characterization of regret representations

*Setting.* Let $Z$ be a finite set of prizes and $\Delta(Z)$ the set of probability distributions on $Z$ with the Euclidean metric $d$. Menus are the nonempty closed subsets of $\Delta(Z)$; the set $\mathcal A$ of menus carries the Hausdorff metric

$$d_h(A, B) = \max\{\max_{p \in A} \min_{q \in B} d(p, q),\ \max_{p \in B} \min_{q \in A} d(p, q)\}$$

and the mixture

$$\alpha A + (1-\alpha) B = \{\alpha p + (1-\alpha) q : p \in A, q \in B\}.$$

Expected-utility functions on $\Delta(Z)$ are identified with vectors $u \in \mathbb R^Z$, $u(p) = p \cdot u$, and

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\}.$$

A *regret representation* is a pair $(\mu, K)$ of a Borel probability measure $\mu$ on $\mathcal U$ and a constant $K \ge 0$ such that $\succsim$ on $\mathcal A$ is represented by

$$V(A) = \max_{p \in A} \int_{\mathcal U} \big[u(p) - K\big(\max_{q \in A} u(q) - u(p)\big)\big]\, \mu(du).$$

The axioms:

1. Weak order: $\succsim$ is complete and transitive.
2. Strong continuity: (vNM continuity) if $A \succ B \succ C$, there are $\alpha, \bar\alpha \in (0,1)$ with $\alpha A + (1-\alpha) C \succ B \succ \bar\alpha A + (1-\bar\alpha) C$; and (Lipschitz continuity) there are menus $A^*, A_*$ and $M > 0$ such that for all menus $A, B$ and $\alpha \in (0,1)$ with $d_h(A, B) \le \alpha / M$, $(1-\alpha) A + \alpha A^* \succsim (1-\alpha) B + \alpha A_*$.
3. Independence: if $A \succ B$, then $\alpha A + (1-\alpha) C \succ \alpha B + (1-\alpha) C$ for every menu $C$ and $\alpha \in (0, 1]$.
4. Dominance: if $\{p\} \succsim \{q\}$ and $p \in A$, then $A \succsim A \cup \{q\}$.

**Theorem.** A preference $\succsim$ on $\mathcal A$ has a regret representation if and only if it satisfies weak order, strong continuity, independence and dominance.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Additive expected-utility representation of menu preferences](additive-eu-representation-of-menu-preferences.md)
- [Every regret representation is an additive expected-utility representation](regret-representation-is-additive-eu.md)
- [Regret preferences satisfy dominance](regret-preferences-satisfy-dominance.md)
- [Under continuity, dominance is equivalent to strong dominance](dominance-iff-strong-dominance-under-continuity.md)
- [Ordinally equivalent affine functionals are positive affine transforms](ordinally-equivalent-affine-functionals.md)
- [Differences of support functions are dense](differences-of-support-functions-are-dense.md)
- [Support functions of menus](support-functions-of-menus.md)
- [A menu preference has a Lipschitz affine representation on support functions](support-function-representation-of-menu-preferences.md)
- [A Lipschitz linear functional on support functions extends uniquely to all continuous functions](lipschitz-linear-functionals-on-support-functions-extend-uniquely.md)
- [Strong continuity with weak order and independence implies Hausdorff continuity](strong-continuity-implies-hausdorff-continuity.md)

The source's proof (Appendix C.1):

- Necessity is Lemmas 1–2.
- For sufficiency, the additive EU representation yields a Lipschitz linear functional $W$ on support functions representing $\succsim$ (Lemma 7, its own page).
- $v(p) = W(\sigma_{\{p\}})$ is affine, so $v = \bar\alpha \bar u$ for some $\bar u \in \mathcal U$, $\bar\alpha \ge 0$.
- Strong dominance (Lemma 10 gives continuity, then Lemma 11) gives the domination property of $W$ on support functions: if $\bar\alpha \sigma_A(\bar u) = \bar\alpha \sigma_B(\bar u)$ and $\sigma_A \le \sigma_B$, then $A \succsim A \cup B$, and $A \cup B \sim B$ because $\sigma_{A \cup B} = \sigma_B$ and the additive EU representation depends on a menu only through its support function. It extends to the unique continuous linear extension on $C(\mathcal U)$ (Lemma 8, its own page, and Lemma 12), using that the differences of support functions $H^*$ form a dense vector lattice (the density page).
- With the decomposition $W = W^+ - W^-$ into positive functionals (Appendix B, Lemma 9), Lemma 13 and the affine-functional lemma give $W^+(\sigma) = \alpha \bar\alpha \sigma(\bar u)$.
- The Riesz–Markov theorem (Royden, Section 13.4) turns $2\bar\alpha f(\bar u) + W^-(f)$ into a finite positive measure $\mu$, giving the regret representation with $K = 1 + \alpha$. Normalize $\mu$, or use $\tfrac12(\delta_u + \delta_{-u})$ with $K = 0$ when $\mu = 0$.
- The Riesz–Markov step is covered by Mathlib (pinned revision fc4f59e5): `RealRMK.rieszMeasure` with `RealRMK.integral_rieszMeasure` (a positive linear functional on $C_c(X, \mathbb R)$, $X$ locally compact Hausdorff with its Borel $\sigma$-algebra, is integration against `rieszMeasure`), the instance `RealRMK.regular_rieszMeasure` (the measure is regular) and, for compact $X$, the finiteness instance and `CompactlySupportedContinuousMap.continuousMapEquiv` ($C(X, \mathbb R) \simeq C_c(X, \mathbb R)$). $\mathcal U$ is a compact metric space, so the hypotheses hold for $T$ transported along that equivalence; a positive linear functional is monotone. This covers only the positive case: $T = 2\bar\alpha f(\bar u) + W^-(f)$ is positive because $W^-$ is (Lemma 9), so the step still rests on Lemma 9, and no signed representation is taken from Mathlib.
- The proof also uses the positive–negative decomposition of a bounded functional on $C(\mathcal U)$ with the formula $W^+(f) = \sup_{0 \le g \le f} W(g)$ for $f \ge 0$ (Sarver 2008, Appendix B, Lemma 9, which Lemma 13 uses). Lemmas 7, 8 and 10 are stated on their own pages; those for Lemmas 7 and 10 are corollaries assuming the additive EU representation theorem, and the Lemma 8 page does not use it; and the $H^*$ density and lattice facts are the density page.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Section 2 (prizes, menus, Hausdorff metric and mixtures; Section 2.1, the normalized set $\mathcal U$ (1) and Definition 1 with (2)–(3); Section 2.2, Axioms 1–4, the Lipschitz condition compared against the page image), Section 3.1 (Theorem 1). The page takes menus nonempty.
