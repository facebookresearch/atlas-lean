# Disjoint constant families under étale base change

Let $g\colon Y\to X$ be a morphism of schemes and $A$ any set. For $S=X,Y$ write
$C_S(A)=\coprod_{a\in A}S$ over $S$, with the identity on each summand. This is the
étale scheme representing the constant sheaf $A_S$ on the small étale site of $S$.

There is a canonical isomorphism over $Y$

$$
C_X(A)\times_X Y\xrightarrow{\sim}C_Y(A)
$$

that identifies the pullback of the summand labeled $a$ with the summand labeled $a$ by
the identity of $Y$. It is natural in $A$: every function $v\colon A\to B$ sends the
summand labeled $a$ to the one labeled $v(a)$ on both sides. This includes the empty set and
infinite sets, with no quasi-compactness assumption on the disjoint union.

Under the inverse image comparison for representable sheaves, this identification induces
the natural isomorphism $g^{-1}A_X\cong A_Y$ of sheaves of sets.

## Depends on

- [Constant](../../../../schemes-and-morphisms/group-schemes-and-hopf-algebras/group-schemes/constant.md): the scheme $C_S(A)$.
- [The constant sheaf on the small étale site](constant-sheaf-on-the-small-etale-site.md)
- [The exact inverse image on small étale sites](exact-inverse-image-on-small-etale-sites.md)

## Proof depends on

- [Constant Hom Equiv](../../../../schemes-and-morphisms/group-schemes-and-hopf-algebras/group-schemes/constant-hom-equiv.md): locally constant functions on arbitrary test schemes.
- [Constant Hom Equiv comp apply](../../../../schemes-and-morphisms/group-schemes-and-hopf-algebras/group-schemes/constant-hom-equiv-comp-apply.md)
- [Representing objects are unique up to isomorphism](../../../../../CategoryTheory/categories-and-functors/yoneda-lemma-and-representable-functors/uniqueness-of-representing-objects.md)
- [Inverse image of a representable étale sheaf](inverse-image-of-representable-etale-sheaves.md)

## Expansion

- Compare the two families on every test scheme over $Y$, keeping track of the labels when a function identifies several of them.

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of the Stacks Project source repository:
  Section 59.36 (Tag 03PZ) (not read; unverified), Definition 59.36.1 (Tag 03Q0) (not read; unverified)
  and Lemma 59.36.2 (Tag 03Q1) (not read; unverified), for inverse image of sheaves of sets.
- The labeled comparison under base change is derived here.
