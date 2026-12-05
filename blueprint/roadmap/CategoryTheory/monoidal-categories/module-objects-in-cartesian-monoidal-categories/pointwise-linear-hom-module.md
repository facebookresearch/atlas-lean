# Pointwise modules of internal linear maps

In a braided cartesian monoidal category let $R$ be a commutative ring object,
and let $V,W$ be internal $R$-modules. Assume that $V$, $V\times V$ and
$R\times V$ are closed objects and that the equalizer defining the internal
linear Hom $H=\operatorname{Lin}_R(V,W)$ exists.

The object $H$, with its monic inclusion into $W^V$ and its evaluation,
carries a pointwise internal $R$-module structure. For every common
parameter object $T$,

$$
(f+g)(t,v)=f(t,v)+g(t,v),\quad
(-f)(t,v)=-f(t,v),\quad(cf)(t,v)=c(t)f(t,v).
$$

Zero is the zero map. Evaluation is $R$-linear in the map argument
and separately in the vector argument, with this same parameter retained.
Only scalar multiplication in the map argument needs the commutativity
of $R$; additive operations preserve linear maps over any ring.

Curry the pointwise operations into $W^V$ and lift them through the
defining equalizer. The two linearity equations hold by the target module
laws. The universal property for parameterized linear families, evaluation
and the monic inclusion verify the module axioms. Linearity of each map
gives vector-argument linearity; the pointwise formulas give map-argument
linearity. The construction uses only the three closed objects and the
specified equalizer.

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
  Cambridge University Press, 2010, §1.4 (‘Calculus’);
  the treatment of pointwise modules of internal linear maps.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §IV.1, generalized elements, and §IV.7, internal Hom and evaluation.
  [DOI](https://doi.org/10.1007/978-1-4612-0927-0).

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  §1.4, the vector space of linear maps and its evaluation. These are locators in that beta, not in the printed edition.
