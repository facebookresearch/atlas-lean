# Leung's classification of tangent structures

Let $\mathcal M$ be a category. Regard the endofunctor category $\mathrm{End}(\mathcal M)=[\mathcal M,\mathcal M]$
as a monoidal category under composition, with unit $1_{\mathcal M}$, and
$\mathbb N$-[Weil₁](weil-one.md) as a monoidal category under its coproduct $\otimes$, with unit
$\mathbb N$. Write $W=\mathbb N[x]/(x^2)$, $\varepsilon_W$ and $\eta_W$ for its augmentation and
unit, and $+:W^2\to W$, $\ell:W\to2W$, $c:2W\to2W$ and $v:W^2\to2W$ for the maps of the
[tangent structure on Weil](tangent-structure-on-weil.md), given by the same formulas over
$\mathbb N$. A strong monoidal functor is a functor $F$ with natural isomorphisms
$F(A)\circ F(B)\cong F(A\otimes B)$ and $1_{\mathcal M}\cong F(\mathbb N)$ satisfying the
associativity and unit coherence conditions.

**Theorem.** To give a [tangent structure](../tangent-structures/tangent-structure.md)
on $\mathcal M$ is equivalent, up to isomorphism, to giving a strong monoidal functor
$F:\mathbb N\text{-}\mathbf{Weil}_1\to\mathrm{End}(\mathcal M)$ such that

1. $F$ preserves the [foundational pullbacks](weil-finite-products-and-coproducts.md): for every
   product $A=A_1\times A_2$ in $\mathbb N$-Weil₁, regarded as the pullback of the two
   augmentations, and every object $B$, $F$ sends the square formed by $B\otimes\pi_1$,
   $B\otimes\pi_2$, $B\otimes\varepsilon_1$ and $B\otimes\varepsilon_2$ to a pullback; and
2. $F$ preserves the equalizer $W^2\xrightarrow{v}2W\rightrightarrows W$ of
   $W\otimes\varepsilon_W$ and $\eta_W\circ(\varepsilon_W\otimes\varepsilon_W)$.

These limits are taken pointwise in $\mathrm{End}(\mathcal M)$. The tangent structure determined
by $F$ is

$$
(F(W),\;F(\varepsilon_W),\;F(\eta_W),\;F(+),\;F(\ell),\;F(c)),
$$

with $T_n=F(W^n)$ and $T^n=F(nW)$. Conversely, a tangent structure determines such an $F$ with
$F(W^{n_1}\otimes\cdots\otimes W^{n_m})=T_{n_1}\circ\cdots\circ T_{n_m}$ on objects. Every
morphism of $\mathbb N$-Weil₁ is built from $\varepsilon_W$, $\eta_W$, $+$, $\ell$, $c$, identities
and the projections $W^n\to W$ by composition, tensor products and the maps induced into
foundational pullbacks, and this determines $F$ on morphisms.

Replacing $\mathrm{End}(\mathcal M)$ by an arbitrary monoidal category $\mathcal G$, a strong
monoidal functor $(\mathbb N\text{-}\mathbf{Weil}_1,\otimes,\mathbb N)\to\mathcal G$ sending the
diagrams of 1 and 2 to limits in $\mathcal G$ is called a tangent structure internal to
$\mathcal G$; a tangent structure on $\mathcal M$ is the same as a tangent structure internal to
$\mathrm{End}(\mathcal M)$ whose limits in 1 and 2 are pointwise, as in the theorem.

## Depends on

- [The subcategory Weil₁](weil-one.md)
- [Weil carries a tangent structure](tangent-structure-on-weil.md)
- [Finite products and coproducts of Weil algebras](weil-finite-products-and-coproducts.md)
- [Tangent structures and tangent categories](../tangent-structures/tangent-structure.md)
- [Functor](../../../categories-and-functors/functor.md)

## Proof depends on

## Sources

- P. Leung, *Classifying tangent structures using Weil algebras*, Theory and Applications of
  Categories 32 (2017), no. 9, 286–337: Theorem 14.1 and its proof, Definition 14.2 and
  Corollary 14.3; Definition 12.2 (the functor on objects); Definition 8.1, Proposition 9.5 and
  Section 10 (every morphism of $\mathbb N$-Weil₁ is constructible).
  [TAC](http://www.tac.mta.ca/tac/volumes/32/9/32-09abs.html).
- R. Garner, *An embedding theorem for tangent categories*, Advances in Mathematics 323 (2018),
  668–687, doi:10.1016/j.aim.2017.10.039, Theorem 7 and its proof sketch, which state the
  correspondence with the limits taken pointwise in $[\mathcal C,\mathcal C]$, and Corollary 8.
  Leung's Theorem 14.1 and Corollary 14.3 do not say "pointwise"; the page follows Garner's
  Theorem 7 for the theorem and for the comparison with internal tangent structures.
  [arXiv:1704.08386v3, the final journal version](https://arxiv.org/abs/1704.08386v3).
