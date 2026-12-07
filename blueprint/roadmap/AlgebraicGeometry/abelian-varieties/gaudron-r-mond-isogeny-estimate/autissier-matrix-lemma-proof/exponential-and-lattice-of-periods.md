# The exponential and the lattice of periods of a complex abelian variety

Let $A$ be a complex
[abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
of dimension $g \ge 1$, and let $T_A$ be the tangent space at the origin of the complex Lie group
$A(\mathbb{C})$, a complex vector space of dimension $g$.

1. There is a unique homomorphism of complex manifolds $\exp_A \colon T_A \to A(\mathbb{C})$ such
   that, for each $v \in T_A$, the map $z \mapsto \exp_A(z v)$ is the one-parameter subgroup
   $\mathbb{C} \to A(\mathbb{C})$ corresponding to $v$. Its differential at $0$ is the identity of
   $T_A$.
2. The map $\exp_A$ is surjective, and its kernel $\Gamma_A$, the **lattice of periods** of $A$, is a
   full lattice in $T_A$: a subgroup $\mathbb{Z} e_1 + \dots + \mathbb{Z} e_{2g}$ with $e_1, \dots,
   e_{2g}$ linearly independent over $\mathbb{R}$.

Hence $\exp_A$ induces an isomorphism of analytic groups $T_A / \Gamma_A \simeq A(\mathbb{C})$, and
$A(\mathbb{C}) \simeq \mathbb{C}^g / L$ for a full lattice $L$ in $\mathbb{C}^g$.

Milne proves item 2 as follows. As the differential of $\exp_A$ at $0$ is an isomorphism, $\exp_A$ is
a local isomorphism at $0$ by the inverse function theorem, so its image is an open subgroup of
$A(\mathbb{C})$; it is also closed, its complement being a union of cosets, so it is all of the
connected space $A(\mathbb{C})$. A neighbourhood $U$ of $0$ on which $\exp_A$ is injective meets
$\Gamma_A$ only in $0$, so $\Gamma_A$ is discrete, hence a lattice in the real vector space $T_A$ of
dimension $2g$; it has rank $2g$, as otherwise $T_A / \Gamma_A \simeq A(\mathbb{C})$ would not be
compact.

Autissier writes $T_A = \Gamma(A; \Omega_{A/\mathbb{C}})^\vee$, and Gaudron and Rémond write $t_A$
and $\Omega_A$ for the tangent space at the origin and the lattice of periods. The identification
of $\Gamma(A; \Omega_{A/\mathbb{C}})^\vee$ with the tangent space at the origin: No source cited here
states this step.

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md),
  for complex abelian varieties

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.0 (March 16, 2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Proposition 2.1 and its proof,
  pp. 10–11, and the remark after it, p. 11 ($A(\mathbb{C}) \simeq \mathbb{C}^g / L$ for a full
  lattice $L$).
- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: §3.1, Définition, p. 4 ($T_A$, $\Gamma_A$ and the
  isomorphism $A(\mathbb{C}) \simeq T_A / \Gamma_A$ of analytic groups). The published version,
  Math. Z. 273 (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, read in the
  version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>: p. 2 (the notation
  $t_A$ and $\Omega_A$). The published version, Comment. Math. Helv. 89 (2014), 343–403,
  <https://doi.org/10.4171/CMH/322>, was not read.
