# Garner's embedding theorem

**Theorem.** Every small [tangent category](../tangent-structures/tangent-structure.md)
$\mathcal C$ admits a full embedding into a
[representable tangent category](../tangent-structures/representable-tangent-structure.md)
which is a tangent functor: a fully faithful functor $Y:\mathcal C\to\mathcal R$ that preserves
the pullback powers $T_nX$ and the equalizers of the universality of the vertical lift, together
with a natural isomorphism $Y\circ T\cong T\circ Y$ compatible with $p$, $0$, $+$, $\ell$ and $c$.
Here $\mathcal R$ is cartesian closed and each of its functors $T_n$ is isomorphic to an
exponential $(-)^{D_n}$.

The embedding is the enriched Yoneda embedding. Let $\mathbf W$ be the tangent category
$\mathbb N$-[Weil₁](weil-one.md), and let $\mathcal E$ be the full subcategory of the functor
category $[\mathbf W,\mathbf{Set}]$ on the functors that send the tangent limits of $\mathbf W$ (its
pullback powers $T_nA$ and its equalizers of the universality of the vertical lift) to limits in
$\mathbf{Set}$. Then $\mathcal E$ is complete, cocomplete and cartesian closed, its monoidal
structure induced by Day convolution is the cartesian product, tangent categories are the same as
$\mathcal E$-enriched categories with powers by representables, and for a small tangent category
$\mathcal C$ the $\mathcal E$-enriched Yoneda embedding
$\mathcal C\to[\mathcal C^{\mathrm{op}},\mathcal E]$ is a full tangent-preserving embedding into
the underlying tangent category of $[\mathcal C^{\mathrm{op}},\mathcal E]$, which is
representable. Concretely, $[\mathcal C^{\mathrm{op}},\mathcal E]$ is the tangent category of
tangent modules from $\mathcal C$ to $\mathbf W$.

## Depends on

- [Tangent structures and tangent categories](../tangent-structures/tangent-structure.md)
- [Representable tangent structures from infinitesimal objects](../tangent-structures/representable-tangent-structure.md)
- [The subcategory Weil₁](weil-one.md)
- [Monoidal closed category](../../../monoidal-categories/closed-monoidal-categories/monoidal-closed-category.md)

## Proof depends on

- [Leung's classification of tangent structures](leung-classification.md)

## Sources

- R. Garner, *An embedding theorem for tangent categories*, Advances in Mathematics 323 (2018),
  668–687, doi:10.1016/j.aim.2017.10.039: Theorem 24 (the embedding), Theorem 28 and
  Proposition 27 (the concrete form through tangent modules), with Definitions 1, 3 and 5,
  Theorem 7 (Leung's classification, used in the proof), Proposition 18, Theorem 19, Lemma 21,
  Corollary 22 and Proposition 23.
  [arXiv:1704.08386v3, the final journal version](https://arxiv.org/abs/1704.08386v3).
