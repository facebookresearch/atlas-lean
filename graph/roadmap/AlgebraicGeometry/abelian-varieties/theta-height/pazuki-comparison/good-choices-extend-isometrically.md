# A good choice of isomorphisms extends isometrically

Let $A$, $L$, $r$, $K$, the [Moret-Bailly model](../moret-bailly-models/moret-bailly-model.md)
$(\pi \colon \mathcal{A} \to \operatorname{Spec} \mathcal{O}_K, i, \overline{\mathcal{L}}, \varphi,
(\varepsilon_x)_{x \in A_{r^2}})$ and the isometric isomorphisms $\tilde i_x \colon t_x^*
\overline{\mathcal{L}}^{\otimes r^2} \to \overline{\mathcal{L}}^{\otimes r^2}$, $x \in
\mathcal{A}_{r^2}(\mathcal{O}_K)$, be as for the
[cubist isometries on a Moret-Bailly model](cubist-extension-of-the-level-r-isomorphisms.md), and
let $(i_x \colon t_x^* \mathcal{L}_K^{\otimes r^2} \to \mathcal{L}_K^{\otimes r^2})_{x}$ be a good
choice of isomorphisms, defined over $K$, as for a
[good choice of isomorphisms](../theta-embeddings/good-choice-of-isomorphisms.md). Then each $\tilde i_x$ coincides with $i_x$
up to a root of unity, and each $i_x$ extends to an isometric isomorphism of hermitian line bundles
$i_x \colon t_x^* \overline{\mathcal{L}}^{\otimes r^2} \to \overline{\mathcal{L}}^{\otimes r^2}$
on $\mathcal{A}$.

Pazuki's proof: for any two points $x$ and $y$ in $\mathcal{A}_{r^2}(\mathcal{O}_K)$, $\tilde
i_{x+y} \circ (\tilde i_x \circ t_x^* \circ \tilde i_y)^{-1}$ is an isometric automorphism of the
hermitian line bundle $\overline{\mathcal{L}}^{\otimes r^2}$, hence the multiplication by a root of
unity. Define $\lambda_x \in K^\times$ by $i_x = \lambda_x \tilde i_x$; the map $x \mapsto
[\lambda_x]$ is a homomorphism from the finite abelian group $A_{r^2}(K)$ to the torsion-free group
$K^\times / \mu_\infty(K)$, so it is
[trivial](../../../../GroupTheory/abelian-groups/units-of-a-field-modulo-roots-of-unity/eq-one-of-finite-to-units-quotient-torsi.md),
and each $\tilde i_x$ coincides with $i_x$ up to a root of unity. Therefore $i_x$ extends to an
isometric isomorphism.

## Depends on

- [The cubist isometries on a Moret-Bailly model](cubist-extension-of-the-level-r-isomorphisms.md),
  for the setting and the isometries $\tilde i_x$
- [Good choice of isomorphisms](../theta-embeddings/good-choice-of-isomorphisms.md), for good choices
  $(i_x)$
- [Moret-Bailly models and MB number fields](../moret-bailly-models/moret-bailly-model.md), for the
  model and $\overline{\mathcal{L}}$

## Proof depends on

- [Eq one of finite to units quotient torsion](../../../../GroupTheory/abelian-groups/units-of-a-field-modulo-roots-of-unity/eq-one-of-finite-to-units-quotient-torsi.md),
  for the triviality of $x \mapsto [\lambda_x]$ from $A_{r^2}(K)$ to $K^\times / \mu_\infty(K)$

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>, read in arXiv:0907.1458v2,
  <https://arxiv.org/pdf/0907.1458v2>: §5.1, p. 16 (the good choice $(i_x)$ over $K$), and the
  proof of Proposition 5.1, part (i), pp. 16–17.
