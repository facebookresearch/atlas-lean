# Representable tangent structures from infinitesimal objects

Let $\mathcal X$ be a cartesian category, that is, a category with finite products. An object $A$
is an *exponent object* if the exponential $X^A$ exists for every object $X$, and an endofunctor of
$\mathcal X$ is *representable* if it is isomorphic to $(-)^A$ for an exponent object $A$.
$\mathcal X$ has **representable tangent structure** if it has a
[tangent structure](tangent-structure.md) $(T,p,0,+,\ell,c)$ in which every iterate $T^n$ and
every pullback power $T_n$ is representable; such a tangent structure is necessarily
[cartesian](cartesian-tangent-category.md).

An **infinitesimal object** in $\mathcal X$ is an object $D$ with morphisms
$\odot:D\times D\to D$, $\wp:1\to D$ and $\delta:D\to D\star D$ such that the following hold;
$!$ denotes a morphism to the terminal object.

1. $(D,\odot)$ is a commutative semigroup and $\wp$ is a zero for it:
   $\odot\circ\sigma=\odot$ for the symmetry $\sigma$ of $D\times D$,
   $\odot\circ(\odot\times1)=\odot\circ(1\times\odot)$ up to the associativity isomorphism, and
   $\odot\circ\langle\wp\circ!,1\rangle=\wp\circ\,!=\odot\circ\langle1,\wp\circ!\rangle$.
2. The pushout powers of $\wp:1\to D$ exist: $D\star D$ is the pushout of $\wp$ along itself, with
   coprojections $\imath_0,\imath_1$, and $D(n)=D\star\cdots\star D$ ($n$ factors) the $n$-fold
   one, with $D(0)=1$ and $D(1)=D$.
3. $\delta$ makes $(D,\wp)$ a cocommutative comonoid in the category $1/\mathcal X$ of pointed
   objects with respect to its coproduct $\star$, the counit being the unique map to the terminal
   object: $(\delta\star1)\circ\delta=(1\star\delta)\circ\delta$, $c_\star\circ\delta=\delta$ for the
   symmetry $c_\star$ of $D\star D$, and $(!\star1)\circ\delta=1_D=(1\star\,!)\circ\delta$.
4. $\delta\circ\odot=\langle\imath_0\circ\odot\,|\,\imath_1\circ\odot\rangle\circ(1\times\delta)$
   as morphisms $D\times D\to D\star D$, where the copairing is taken out of $D\times(D\star D)$,
   the pushout of two copies of $D\times D$ along $1\times\wp$.
5. The morphism
   $r=\langle\imath_0\circ\odot\,|\,\imath_1\circ\pi_0\rangle\circ(\delta\times1):D\times D\to D\star D$,
   with the copairing taken out of $(D\star D)\times D$, the pushout of two copies of $D\times D$
   along $\wp\times1$, is a coequalizer of $\langle\wp\circ!,\wp\circ!\rangle$ and
   $\langle\wp\circ!,1\rangle:D\to D\times D$.
6. Every finite power $D^n$ and every $D(n)$ is an exponent object.

**Theorem.** A cartesian category has representable tangent structure if and only if it has an
infinitesimal object. Under this correspondence $T=(-)^D$, $T^n=(-)^{D^n}$ and
$T_n=(-)^{D(n)}$, and the projection $p$, the zero $0$, the addition $+$, the vertical lift $\ell$
and the canonical flip $c$ are induced by $\wp$, by $!:D\to1$, by $\delta$, by $\odot$ and by the
symmetry of $D\times D$; condition 5 is the translation of the universality of the vertical
lift. Every element of an infinitesimal object squares to the zero $\wp$:
$\odot\circ\Delta=\wp\circ\,!:D\to D$, where $\Delta$ is the diagonal.

When $\mathcal X$ is cartesian closed, Garner calls a tangent structure on it representable if
each $T_n$ is isomorphic to $(-)^{D_n}$ for some object $D_n$, equivalently if $T\cong(-)^D$ for
some object $D$ and all the finite fibre coproducts $D\star\cdots\star D$ of $D$ over the point
$1\to D$ at which evaluation is $p$ exist. This is the notion of representable tangent category in
[Garner's embedding theorem](../weil-algebras-and-tangent-structure/garner-embedding-theorem.md).

**Example.** Let $\mathcal X$ be cartesian closed with finite limits and let $R$ be a commutative
rig object satisfying the rig form of the [Kock–Lawvere axiom](../../../../Geometry/differential-geometry/synthetic-differential-geometry/kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md): the morphism
$R\times R\to R^D$, $(a,b)\mapsto(d\mapsto a+b\cdot d)$, is invertible, where
$D=\{d\in R:d^2=0\}$ is the [object of first-order infinitesimals](../../../../Geometry/differential-geometry/synthetic-differential-geometry/kock-lawvere-axiom/the-kock-lawvere-axiom/first-order-infinitesimals.md).
Write $D(n)=\{(d_1,\ldots,d_n)\in D^n:d_id_j=0\text{ for all }i,j\}$. An object $M$ *perceives*
a cocone as a colimit if $M^{(-)}$ sends it to a limit cone. $M$ is *infinitesimally linear* if it
perceives the square formed by $0:1\to D$ and $\langle1,0\rangle,\langle0,1\rangle:D\to D(2)$ as a
pushout and each $D(n)$ as the corresponding pushout power, and *vertically linear* if it perceives
$\langle0,1\rangle,\langle0,0\rangle:D\rightrightarrows D\times D$ followed by
$(d_1,d_2)\mapsto(d_1d_2,d_1):D\times D\to D(2)$ as a coequalizer; this is a fork, and the map is
the one condition 5 gives. If $R$ is infinitesimally
linear, the full subcategory of infinitesimally and vertically linear objects contains $R$, is a
finitely complete cartesian closed subcategory, and carries a cartesian tangent structure with
$T=(-)^D$ and $T_n=(-)^{D(n)}$, whose addition, zero, lift and flip are induced by the diagonal
$D\to D(2)$, by $D\to1$, by multiplication $D\times D\to D$ and by the twist of $D\times D$.

## Depends on

- [Tangent structures and tangent categories](tangent-structure.md)
- [Cartesian tangent categories](cartesian-tangent-category.md)
- [Monoidal closed category](../../../monoidal-categories/closed-monoidal-categories/monoidal-closed-category.md)
- [Categories with finite limits](../../../limits-and-colimits/limits-of-diagrams/finite-limits.md)

## Proof depends on

## Sources

- J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Applied Categorical Structures 22 (2014), no. 2, 331–417, doi:10.1007/s10485-013-9312-0: §5.2,
  the definition of representable tangent structure, Definition 5.6 ([Infsml.1]–[Infsml.6]),
  Proposition 5.7, its synopsis of the correspondence, and Lemma 5.8; for the example, §5.1,
  Definitions 5.1–5.3 and Proposition 5.4. Definition 5.2 there prints the fork with
  $\langle\cdot,\pi_1\rangle$, that is $(d_1,d_2)\mapsto(d_1d_2,d_2)$, whose composites with
  $\langle0,1\rangle$ and $\langle0,0\rangle$ differ; the page uses $(d_1,d_2)\mapsto(d_1d_2,d_1)$,
  the map of condition 5, which coequalizes them, as the proof of Proposition 5.4 needs.
  [Authors' copy](https://www.reluctantm.com/gcruttw/publications/sman3.pdf).
- R. Garner, *An embedding theorem for tangent categories*, Advances in Mathematics 323 (2018),
  668–687, doi:10.1016/j.aim.2017.10.039, Definition 3 and Example 4.
  [arXiv:1704.08386v3, the final journal version](https://arxiv.org/abs/1704.08386v3).
- J. Rosický, *Abstract tangent functors*, Diagrammes 12 (1984), exp. no. 3, JR1–JR11, §4
  (representable tangent functors) and Example 3.
  [Numdam](http://www.numdam.org/item/DIA_1984__12__A3_0/).
