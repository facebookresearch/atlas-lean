# Moret-Bailly models and MB number fields

Let $K$ be a number field with ring of integers $\mathcal{O}_K$. A **semi-stable group scheme** over
$\mathcal{O}_K$ is a smooth commutative separated group scheme $\pi \colon \mathcal{A} \to
\operatorname{Spec} \mathcal{O}_K$ of finite type such that the components of its fibres are
extensions of abelian varieties by tori; the fibres need not be connected. A
[hermitian line bundle](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md) $\overline{\mathcal{L}}$
on $\mathcal{A}$ is **cubist** if the $\mathbb{G}_m$-torsor defined by $\mathcal{L}$ carries a cubist
structure in the sense of Moret-Bailly given by a section of $\mathcal{D}_3(\mathcal{L})$ of norm
one: writing $p_I \colon \mathcal{A}^3 \to \mathcal{A}$, $(x_1, x_2, x_3) \mapsto \sum_{i \in I}
x_i$, for the nonempty subsets $I \subset \{1, 2, 3\}$, there is an isometric isomorphism

$$\mathcal{D}_3(\overline{\mathcal{L}}) = \bigotimes_{\emptyset \ne I \subset \{1, 2, 3\}} \bigl(
p_I^* \overline{\mathcal{L}} \bigr)^{\otimes (-1)^{\# I}} \xrightarrow{\ \sim\ }
\overline{\mathcal{O}_{\mathcal{A}^3}}$$

onto the trivial hermitian line bundle ($\lVert 1 \rVert = 1$) that satisfies Moret-Bailly's
symmetry and cocycle conditions. Then $\varepsilon^* \overline{\mathcal{L}}$ is trivial for the zero
section $\varepsilon$, and when $\mathcal{A}_K$ is an abelian variety the first Chern form of
$\overline{\mathcal{L}}$ is translation invariant on each complex torus $\mathcal{A}_\sigma(\mathbb{C})$,
$\sigma \colon K \to \mathbb{C}$; for an abelian scheme these two properties characterize cubist
hermitian line bundles. If $\mathcal{A}_K$ is an abelian variety and $\mathcal{L}_K$ is ample,
$\pi_* \mathcal{L}$ is locally free of rank $\rho(\mathcal{L}) = c_1(\mathcal{L}_{\overline{\mathbb{Q}}})^g / g!$, where
$g = \dim \mathcal{A}_K$, and $\pi_* \overline{\mathcal{L}}$ denotes $\pi_* \mathcal{L}$ with the
$L^2$ metrics

$$\lVert s \rVert_\sigma^2 = \int_{\mathcal{A}_\sigma(\mathbb{C})} \lVert s(x)
\rVert_{\overline{\mathcal{L}}}^2 \, d\mu(x),$$

$\mu$ the normalized Haar measure of $\mathcal{A}_\sigma(\mathbb{C})$. The Arakelov degree of a
hermitian vector bundle $\overline{\mathcal{E}}$ on $\operatorname{Spec} \mathcal{O}_K$ is
$\widehat{\deg}(\overline{\mathcal{E}}) = \widehat{\deg}(\det \overline{\mathcal{E}})$, the
[arithmetic degree](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md) of its
determinant with the induced metrics.

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over $\overline{\mathbb{Q}}$, $L$ an ample
[symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md) line bundle on
$A$ and $F$ a finite subset of $A(\overline{\mathbb{Q}})$. A **Moret-Bailly model** (MB-model) of
$(A, L, F)$ over a number field $K \subset \overline{\mathbb{Q}}$ consists of:

1. a semi-stable group scheme $\pi \colon \mathcal{A} \to \operatorname{Spec} \mathcal{O}_K$;
2. an isomorphism $i \colon A \to \mathcal{A}_{\overline{\mathbb{Q}}}$ of abelian varieties over
   $\overline{\mathbb{Q}}$;
3. a cubist hermitian line bundle $\overline{\mathcal{L}}$ on $\mathcal{A}$;
4. an isomorphism $\varphi \colon L \to i^* \mathcal{L}_{\overline{\mathbb{Q}}}$ of line bundles on
   $A$;
5. for every $P \in F$, a section $\varepsilon_P \colon \operatorname{Spec} \mathcal{O}_K \to
   \mathcal{A}$ of $\pi$ whose geometric point $\varepsilon_{P, \overline{\mathbb{Q}}}$ is $i(P)$;

such that some closed subscheme $\mathcal{K}$ of $\mathcal{A}$, flat and finite over
$\operatorname{Spec} \mathcal{O}_K$, satisfies $i^{-1}(\mathcal{K}_{\overline{\mathbb{Q}}}) =
K(L^{\otimes 2})$, the finite subgroup of the $x \in A$ with $t_x^* L^{\otimes 2} \cong L^{\otimes
2}$. Given $(A, L, r)$ with $r > 0$ an even integer, a number field $K$ is an **MB number field** if
there is an MB-model of $(A, L, A_{r^2})$ over $K$, where $A_{r^2}$ is the
set of points of $A(\overline{\mathbb{Q}})$ of order dividing $r^2$.

Pazuki writes item 4 as "an isomorphism $\varphi$ as in 2.5"; its type is the one his Theorem 3.4 (iii)
and (iv) use, an isomorphism $L \cong i^* \mathcal{L}_{\overline{\mathbb{Q}}}$. He also observes
(Remark 3.5) that replacing $\overline{\mathcal{L}}$ by $\overline{\mathcal{L}}^{\otimes r^2}$ in an
MB-model gives an MB-model again.

## Expansion

- State the full definition of a cubist structure on a $\mathbb G_m$-torsor, including the symmetry and cocycle identities in Moret-Bailly, Pinceaux de variétés abéliennes, I.2.4.5 (i) and (iii). Establish the converse for an abelian scheme: an isometrically trivial restriction at the identity and translation-invariant first Chern forms imply cubistness. Pazuki §3.2 also points to Breen, Fonctions thêta et théorème du cube, for the properties of MB-models.
- Establish coherence of $\pi_*\mathcal M$ for every line bundle $\mathcal M$ on the semi-stable group scheme with abelian generic fibre, using the Moret-Bailly lemma cited in Pazuki §3.1. Separately establish ampleness of $\mathcal L$ on $\mathcal A$ when $\overline{\mathcal L}$ is cubist and $\mathcal L_K$ is ample, using Moret-Bailly, Pinceaux de variétés abéliennes, VI.2.0–2.1, pp. 133–134, and the Raynaud result cited there.
- Justify the tensor-power assertion of Remark 3.5 with its precise hypotheses: determine when replacing $L$, $\overline{\mathcal L}$, and $\varphi$ by their $r^2$-th tensor powers gives an MB-model on the same group scheme with the same sections. In particular, account for the finite flat closed subscheme with geometric generic fibre identified with $K(L^{\otimes 2r^2})$; the original model supplies one for $K(L^{\otimes 2})$.

## Depends on


- [Arithmetic varieties and hermitian vector bundles](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md),
  for hermitian line and vector bundles
- [Arithmetic degree and arithmetic intersection numbers](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md),
  for the Arakelov degree on $\operatorname{Spec} \mathcal{O}_K$
- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over $\overline{\mathbb{Q}}$
- [Is Symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md), for
  symmetric line bundles
- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), for the group
  $K(L^{\otimes 2})$
- [Moret-Bailly's operator $\mathcal{D}_n$](../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/diff.md)

## Proof depends on

- [Isometric triviality at the zero section](cubist-zero-section.md)
- [Translation invariance of the cubist first Chern form](cubist-chern-translation-invariance.md)

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: §3.1, pp. 31–32 (semi-stable group schemes, cubist hermitian
  line bundles, the hermitian vector bundle $\pi_* \overline{\mathcal{L}}$); Definition 3.1, p. 32;
  Definition 3.2, p. 32; Theorem 3.4 (iii)–(iv), pp. 33–34; Remark 3.5, p. 34; §2.2, p. 26 (the
  Arakelov degree of a hermitian vector bundle); the numbering agrees with arXiv:0907.1458v2.
  In the introduction to his §3, Pazuki follows J.-B. Bost, *Intrinsic heights of stable varieties and
  abelian varieties*, Duke Math. J. 82 (1996), 21–70, §4.2. (not read; unverified)
