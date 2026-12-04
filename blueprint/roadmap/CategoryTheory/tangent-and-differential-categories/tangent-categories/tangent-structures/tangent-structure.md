# Tangent structures and tangent categories

Let $\mathcal X$ be a category. Composition is written $g\circ f$; the sources write it in
diagrammatic order.

**Additive bundles.** An *additive bundle* over an object $A$ is a commutative monoid in the slice
category $\mathcal X/A$: a morphism $q:E\to A$ all of whose pullback powers
$E_n=E\times_A\cdots\times_A E$ ($n$ factors, projections $\pi_0,\ldots,\pi_{n-1}$) exist, with
morphisms $+:E_2\to E$ and $0:A\to E$ such that $q\circ+=q\circ\pi_0=q\circ\pi_1$ and
$q\circ0=1_A$, and $+$ is associative and commutative with unit $0$. A *morphism of additive
bundles* from $q:E\to A$ to $q':E'\to A'$ is a pair $f:E\to E'$, $g:A\to A'$ with
$q'\circ f=g\circ q$, $f\circ+=+'\circ(f\times_g f)$ and $f\circ0=0'\circ g$.

**Tangent structure.** A *tangent structure* $\mathbb T=(T,p,0,+,\ell,c)$ on $\mathcal X$
consists of the following data, subject to the following conditions.

1. A functor $T:\mathcal X\to\mathcal X$ and a natural transformation $p:T\Rightarrow1_{\mathcal X}$
   such that, for every object $M$, all pullback powers
   $T_nM=TM\times_M\cdots\times_M TM$ of $p_M$ exist and are preserved by every iterate
   $T^m$, $m\in\mathbb N$.
2. Natural transformations $+:T_2\Rightarrow T$ and $0:1_{\mathcal X}\Rightarrow T$ making each
   $p_M:TM\to M$ an additive bundle. Since $T$ preserves the pullback powers $T_nM$, the triple
   $(T(p_M),T(+_M),T(0_M))$ is again an additive bundle, over $TM$, and so is
   $(p_{TM},+_{TM},0_{TM})$.
3. A natural transformation $\ell:T\Rightarrow T^2$, the *vertical lift*, such that
   $(\ell_M,0_M)$ is a morphism of additive bundles from $(p_M,+_M,0_M)$ to
   $(T(p_M),T(+_M),T(0_M))$.
4. A natural transformation $c:T^2\Rightarrow T^2$, the *canonical flip*, such that
   $(c_M,1_{TM})$ is a morphism of additive bundles from $(T(p_M),T(+_M),T(0_M))$ to
   $(p_{TM},+_{TM},0_{TM})$.
5. Coherence of $\ell$ and $c$: writing $\ell_T$ and $c_T$ for the transformations with components
   $\ell_{TM}$ and $c_{TM}$, one has $c\circ c=1$, $c\circ\ell=\ell$, $T(\ell)\circ\ell=\ell_T\circ\ell$,
   $c_T\circ T(c)\circ c_T=T(c)\circ c_T\circ T(c)$ and $c_T\circ T(c)\circ\ell_T=T(\ell)\circ c$.
6. Universality of the vertical lift: for every $M$ the morphism
   $v_M=T(+_M)\circ\langle\ell_M\circ\pi_0,\,0_{TM}\circ\pi_1\rangle:T_2M\to T^2M$ is an equalizer
   of $T(p_M)$ and $0_M\circ p_M\circ p_{TM}:T^2M\to TM$. The pairing lands in $T(T_2M)$, the
   pullback of $T(p_M)$ along itself, which $T$ preserves.

A *tangent category* is a category with a tangent structure. Given the other conditions, the last
one is equivalent to the square formed by $v_M$, $T(p_M)$, $p_M\circ\pi_0:T_2M\to M$ and
$0_M:M\to TM$ being a pullback. It is also equivalent to the following: every
$f:X\to T^2M$ with $T(p_M)\circ f=0_M\circ p_M\circ p_{TM}\circ f$ has a unique
$\{f\}:X\to TM$ with $f=T(+_M)\circ\langle\ell_M\circ\{f\},\,0_{TM}\circ p_{TM}\circ f\rangle$.

This is Cockett and Cruttwell's definition. Rosický's original definition asks the bundles to
be commutative groups and the vertical lift $\ell_M$ itself to be an equalizer of $T(p_M)$,
$p_{TM}$ and $0_M\circ p_M\circ p_{TM}$; when the bundles are commutative groups, that condition
is equivalent, given the other conditions, to the universality of the vertical lift.

**Morphisms.** A *morphism of tangent categories* $(\mathcal X,\mathbb T)\to(\mathcal X',\mathbb T')$
is a functor $F:\mathcal X\to\mathcal X'$ with a natural transformation
$\alpha:F\circ T\Rightarrow T'\circ F$ such that

$$
p'_F\circ\alpha=F(p),\qquad\alpha\circ F(0)=0'_F,\qquad
\alpha\circ F(+)=+'_F\circ\alpha_2,
$$

$$
\ell'_F\circ\alpha=T'(\alpha)\circ\alpha_T\circ F(\ell),\qquad
c'_F\circ T'(\alpha)\circ\alpha_T=T'(\alpha)\circ\alpha_T\circ F(c),
$$

where $\alpha_2=\langle\alpha\circ F(\pi_0),\,\alpha\circ F(\pi_1)\rangle:F(T_2M)\to T'_2(FM)$.
It is *strong* if $\alpha$ is invertible and $F$ preserves the pullbacks $T_nM$ and the equalizers
$v_M$; strong morphisms are also called *tangent functors*.

## Depends on

- [Category](../../../categories-and-functors/category.md)
- [Functor](../../../categories-and-functors/functor.md)
- [Natural transformation](../../../categories-and-functors/natural-transformation.md)
- [Limit of a diagram](../../../limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)

## Proof depends on

## Sources

- J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Applied Categorical Structures 22 (2014), no. 2, 331–417, doi:10.1007/s10485-013-9312-0:
  Definitions 2.1 and 2.2 (additive bundles and their morphisms), Definition 2.3 (tangent
  structure), Lemma 2.12 (the two equivalent forms of universality), Lemma 3.10 (comparison with
  Rosický's form when the bundles are groups) and Definition 2.7 (morphisms and strong morphisms).
  [Authors' copy](https://www.reluctantm.com/gcruttw/publications/sman3.pdf).
- P. Leung, *Classifying tangent structures using Weil algebras*, Theory and Applications of
  Categories 32 (2017), no. 9, 286–337, Definitions 2.3, 2.5 and 2.6.
  [TAC](http://www.tac.mta.ca/tac/volumes/32/9/32-09abs.html).
- R. Garner, *An embedding theorem for tangent categories*, Advances in Mathematics 323 (2018),
  668–687, doi:10.1016/j.aim.2017.10.039, Definition 1 and Definition 5 (tangent functors).
  [arXiv:1704.08386v3, the final journal version](https://arxiv.org/abs/1704.08386v3).
- J. Rosický, *Abstract tangent functors*, Diagrammes 12 (1984), exp. no. 3, JR1–JR11, §2, for
  the original group-bundle definition.
  [Numdam](http://www.numdam.org/item/DIA_1984__12__A3_0/).
