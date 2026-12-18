# Arakelov slope of a Moret-Bailly model

Let $A$ be an [abelian variety](../../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension $g$ over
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

This node is still to be broken down. A good expansion states and links the proof, for which Pazuki,
in the proof of his Theorem 3.4, refers to J.-B. Bost, *Intrinsic heights of stable varieties and
abelian varieties*, Duke Math. J. 82 (1996), 21–70, §4.3.2; in §3.2 he attributes the properties of
Moret-Bailly models behind it to Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129
(1985), and *Sur l'équation fonctionnelle de la fonction thêta de Riemann*, Compositio Math. 75
(1990), 203–217.

## Depends on

- [Moret-Bailly models and MB number fields](moret-bailly-model.md), for $\pi_*
  \overline{\mathcal{L}}$, its rank and its Arakelov degree
- [Stable Faltings height](../../stable-faltings-height/faltings-height.md), for $h_F$
- [Abelian scheme](../../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over $\overline{\mathbb{Q}}$

## Proof depends on

- [The stable Faltings height is invariant under finite extension](../../stable-faltings-height/faltings-height-field-base-change.md),
  for the independence of $h_F^{\mathrm{Del}}(A)$ from the field of definition

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Theorem 3.4 (v), slope formula, p. 34, with the proof reference on p. 34;
  §2.2 and Definition 2.1, p. 26 (the stable Faltings height with Deligne's metric); §3.1, p. 32
  (the rank $\rho$ and the $L^2$ metric); the numbering agrees with arXiv:0907.1458v2. (not read; unverified)
