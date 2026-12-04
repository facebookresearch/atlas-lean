# Pointwise modules of internal linear maps

In a braided cartesian monoidal category let $R$ be a commutative ring object,
and let $V,W$ be the native bundled internal $R$-modules. Assume the three
closed objects $V$, $V\times V$, $R\times V$ and the defining equalizer
for the native object $H=\operatorname{Lin}_R(V,W)$.

The same carrier, inclusion and evaluation of
`CategoryTheory.ModuleObjCat.linearHom` carry a pointwise internal
$R$-module structure. For every common parameter object $T$,
$$
(f+g)(t,v)=f(t,v)+g(t,v),\quad
(-f)(t,v)=-f(t,v),\quad(cf)(t,v)=c(t)f(t,v).
$$
Zero is the zero map. Evaluation is $R$-linear in the map argument
and separately in the vector argument, with this same parameter retained.
Only scalar multiplication in the map argument needs the commutativity
of $R$; additive operations preserve linear maps over any ring.

Curry these pointwise operations into the existing ambient Hom and lift
them through its equalizer. The two defining linearity equations hold
by the target module laws. The native linear-family universal property,
evaluation and the monic inclusion verify the module axioms. Native
vector-argument laws give the vector linearity; the pointwise formula
gives map-argument linearity. No alternate representation, full
cartesian closure, or equalizers at other objects are imposed.

## Depends on

- [Module Obj](module-obj.md)
- [Module Obj Cat](module-obj-cat.md)
- [Linear Hom](linear-hom.md)
- [Evaluation](evaluation.md)
- [Commutative ring object in a cartesian monoidal category](../commutative-ring-object.md)

## Proof depends on

- [Module](module.md)
- [Smul add iff](smul-add-iff.md)
- [Add smul iff](add-smul-iff.md)
- [Hom Linear Map Family Equiv](hom-linear-map-family-equiv.md)
- [Evaluation add hom](evaluation-add-hom.md)
- [Evaluation smul hom](evaluation-smul-hom.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §1.4, the vector space of linear maps and its evaluation.
  [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
  Locators are checked in the August 7, 2009 beta; print numbering remains to verify.
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §IV.1, generalized elements, and §IV.7, internal Hom and evaluation.
  [DOI](https://doi.org/10.1007/978-1-4612-0927-0).
