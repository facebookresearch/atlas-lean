# Arakelov slope of a Moret-Bailly model

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension $g$ over
$\overline{\mathbb{Q}}$, $L$ a symmetric ample line bundle on $A$, $F$ a finite subset of
$A(\overline{\mathbb{Q}})$, and $(\pi \colon \mathcal{A} \to \operatorname{Spec} \mathcal{O}_K, i,
\overline{\mathcal{L}}, \varphi, (\varepsilon_P)_{P \in F})$ a
[Moret-Bailly model](moret-bailly-model.md) of $(A, L, F)$ over a number field $K$, with $\pi_*
\overline{\mathcal{L}}$ the hermitian vector bundle of rank $\rho(L) = (L^g)/g!$ given by the $L^2$
metrics for the normalized Haar measures. Then

$$\frac{\widehat{\deg}(\pi_* \overline{\mathcal{L}})}{[K : \mathbb{Q}] \, \rho(L)} = -\frac{1}{2}
h_F^{\mathrm{Del}}(A) + \frac{1}{4} \log \Bigl( \frac{\rho(L)}{(2\pi)^g} \Bigr),$$

where $h_F^{\mathrm{Del}}(A) = h_F(A) + \frac{g}{2} \log \pi$ is the stable Faltings height in
Deligne's normalization, the metric $\lVert \alpha \rVert_\sigma^2 = \frac{i^{g^2}}{(2\pi)^g}
\int_{A_\sigma(\mathbb{C})} \alpha \wedge \bar\alpha$ on invariant differentials of top degree, and
$h_F$ is the [stable Faltings height](../../stable-faltings-height/faltings-height.md) in Faltings'
normalization, with $2^g$ in place of $(2\pi)^g$: Deligne's metric is $\pi^{-g/2}$ times Faltings'
one, which adds $\frac{g}{2} \log \pi$ to the normalized Arakelov degree. In terms of $h_F$ the right-hand side is
$-\frac{1}{2} h_F(A) + \frac{1}{4} \log \rho(L) - \frac{g}{4} \log(2\pi^2)$. Here
$h_F^{\mathrm{Del}}(A)$ is computed for a model of $A$ over a number field, which does not change
it ([invariance under finite extension](../../stable-faltings-height/faltings-height-field-base-change.md)).

Pazuki states in the same item that $\pi_* \overline{\mathcal{L}}$ is semi-stable; this page states
only the slope formula of Theorem 3.4 (v), which is what the comparison of the theta height and the
Faltings height uses.

## Expansion

For $g \ge 1$, the following steps remain to apply Moret-Bailly's results to this model:

- verify the hypotheses in *Pinceaux*, VIII, §1.0, including cubist symmetry, and check base
  change for the direct image (VI, Corollary 3.5.3);
- obtain a descent system over a finite extension of the number field and extend it over the
  local rings at finite places (Appendix 1, Lemma 1.4);
- identify the rank-one trivialization with the one for a symmetric theta divisor and compare
  the metrics of Moret-Bailly (1990, §§3.1–3.2) with the normalized $L^2$ metric and Deligne's
  metric on the Hodge line;
- compute the norm of the algebraic isomorphism of Appendix 1, Lemma 1.3 for $d=\rho(L)$ and
  recover the slope from the resulting Arakelov degree.

Treat dimension zero separately.

## Depends on

- [Moret-Bailly models and MB number fields](moret-bailly-model.md), for $\pi_*
  \overline{\mathcal{L}}$, its rank and its Arakelov degree
- [Stable Faltings height](../../stable-faltings-height/faltings-height.md), for $h_F$
- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over $\overline{\mathbb{Q}}$

## Proof depends on

- [The stable Faltings height is invariant under finite extension](../../stable-faltings-height/faltings-height-field-base-change.md),
  for the independence of $h_F^{\mathrm{Del}}(A)$ from the field of definition
- [Extension of the rank-one key formula to semistable models](extension-of-the-rank-one-key-formula.md),
  for the integral trivialization in rank one
- [The key formula and the norm of its trivialization](../../../algebraic-curves/arakelov-invariants-of-curves/noether-formula-proof/key-formula.md),
  for the norm on the moduli stack with a symmetric principal theta divisor
- [The determinant line in the key formula under descent](determinant-line-under-descent.md),
  for the algebraic comparison with rank one without assuming $\rho(L)$ invertible on the base

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Theorem 3.4 (v), slope formula, p. 34, with the proof reference on p. 34;
  §2.2 and Definition 2.1, p. 26 (the stable Faltings height with Deligne's metric); §3.1, p. 32
  (the rank $\rho$ and the $L^2$ metric); the numbering agrees with arXiv:0907.1458v2. (not read; unverified)
- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  §2.2, p. 26, §3.1 and Definition 3.1, pp. 31–32, and §3.2, Theorem 3.4 (iv)–(v) and proof,
  pp. 33–34 (not read; unverified).
- J.-B. Bost, *Intrinsic heights of stable varieties and abelian varieties*, Duke Math. J. 82
  (1996), 21–70, §4.3.2 (not read; unverified).
- L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985),
  <https://www.numdam.org/item/AST_1985__129__1_0/>: II, Definition 1.2.4, p. 46, and Remark
  1.2.6.2, p. 47 (cubist symmetry); VI, Proposition 3.1, p. 141, Theorem 3.5 and Corollary 3.5.3,
  pp. 143–144 (ampleness and base change); VIII, §§1.0–1.1, pp. 187–190; Appendix 1, §§1.2–1.4,
  pp. 247–249, and Theorem 2.1, p. 250 (descent systems and algebraic determinant lines).
- L. Moret-Bailly, *Sur l'équation fonctionnelle de la fonction thêta de Riemann*, Compositio
  Math. 75 (1990), 203–217, <https://www.numdam.org/item/CM_1990__75_2_203_0/>: §0.1 and
  Theorem 0.2, pp. 203–204, §§3.1–3.2 and Theorem 3.3, pp. 215–216 (the principal case and
  its metric conventions).
