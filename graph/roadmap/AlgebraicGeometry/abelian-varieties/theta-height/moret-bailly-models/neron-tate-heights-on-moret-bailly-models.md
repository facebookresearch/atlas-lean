# Néron–Tate heights on Moret-Bailly models

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over $\overline{\mathbb{Q}}$, $L$ a
symmetric ample line bundle on $A$, $F$ a finite subset of $A(\overline{\mathbb{Q}})$, and $(\pi
\colon \mathcal{A} \to \operatorname{Spec} \mathcal{O}_K, i, \overline{\mathcal{L}}, \varphi,
(\varepsilon_P)_{P \in F})$ a [Moret-Bailly model](moret-bailly-model.md) of $(A, L, F)$ over a
number field $K$. Then for every $P \in F$

$$\frac{1}{[K : \mathbb{Q}]} \widehat{\deg} \bigl( \varepsilon_P^* \overline{\mathcal{L}} \bigr) =
\hat h_L(P),$$

where $\widehat{\deg}$ is the
[arithmetic degree](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md) of a hermitian line
bundle on $\operatorname{Spec} \mathcal{O}_K$ and $\hat h_L$ is the normalized
[Néron–Tate height](../../abelian-arithmetic-heights/neron-tate-height.md)
attached to $L$.

## Expansion

State and link the following remaining steps:

- For some $N > 0$, extend $\mathcal{L}_K^{\otimes N}$ as a cubist line bundle on the Néron model
  of $\mathcal{A}_K$ (Moret-Bailly, II, Proposition 1.2.1 and III, §4.4). Compare its metrized
  pullback along the Néron section extending $\varepsilon_{P,K}$ with
  $(\varepsilon_P^* \overline{\mathcal{L}})^{\otimes N}$.
- At each archimedean place, establish the uniqueness of the smooth hermitian metric for which
  the cubist trivialization has norm one (Moret-Bailly, II, Proposition 2.1).
- Relate the degree in Moret-Bailly, III, Definition 4.4.1 to the projective height limit for a
  very ample power of $L$. Include the duplication law, a uniform bound for the height comparison
  error, and the normalizations by the tensor exponents and $[K : \mathbb{Q}]$.

## Depends on

- [Moret-Bailly models and MB number fields](moret-bailly-model.md)
- [The Néron–Tate height of an abelian variety over a number field](../../abelian-arithmetic-heights/neron-tate-height.md),
  for $\hat h_L$
- [Arithmetic degree and arithmetic intersection numbers](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md),
  for $\widehat{\deg}$
- [Abelian Scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)

## Proof depends on

- [Néron model over the ring of integers of a number field](../../stable-faltings-height/neron-model-over-a-ring-of-integers.md),
  for the model of $\mathcal{A}_K$ and the extension of the generic identity to a map from $\mathcal{A}$
- [A map to a Néron model that is a homomorphism on the generic fibre is a homomorphism](../../../arithmetic-geometry/neron-models-under-base-change/is-mon-hom-of-is-mon-hom-map.md)
- [Generic-fibre restriction of cubist line bundles over a discrete valuation ring](generic-fibre-restriction-of-cubist-line-bundles.md),
  for comparing the cubist extensions at finite places
- [Theorem of the cube](../../rigidity-line-bundles-and-duality/theorem-of-the-cube.md),
  for the multiplication formula on the generic fibre
- [Absolute logarithmic Weil height of the embedded point](../../abelian-arithmetic-heights/naive-height.md),
  for comparison with the arithmetic degree along the section
- [Multiplication-by-two height sequence](../../abelian-arithmetic-heights/height-sequence.md),
  for passing from the uniform comparison bound to the canonical height

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Theorem 3.4 (ii), p. 33, with the proof reference on p. 34;
  the numbering agrees with arXiv:0907.1458v2. (not read; unverified)
- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49:
  §2.2, p. 26 (Arakelov degree), §3.1 and Definition 3.1, pp. 31–32, §3.2, Theorem 3.4 (ii)
  and its proof reference, pp. 33–34; §4.1, Proposition 4.1, pp. 34–36
  (comparison with projective heights). (not read; unverified)
- L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985),
  <https://numdam.org/item/AST_1985__129__1_0.pdf>: I, Proposition 2.6 (i), pp. 21–22
  (rigidification and cubist structure); II, Theorem 1.1 (i), p. 40, Proposition 1.2.1, p. 45,
  and Proposition 2.1, pp. 48–49; III, §0, p. 61, and §§4.0–4.4, including (4.3.1)–(4.3.4) and
  Definition 4.4.1, pp. 75–79 (the degree and the height on the Néron model).
