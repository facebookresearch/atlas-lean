# Sources and scope of the general-model development

This is a bounded development slice of the maintained homological-algebra programme. Its boundary consists of the targets in the new general-model chapter and the public API checkpoints recorded alongside it. It does not claim an inventory of all ATLAS or all source declarations. The broader merged guide scopes and their stable identities remain intact.

The adopted mathematical specifications are the guide pages at public Main `fa4d5f056bd2b77bc77c17525b987f51a42d1cdb`. The public book and refereed sources below support their mathematics. References use broad verified book or chapter scope.

## unbounded

### Unbounded module models

Nicolas Spaltenstein, *Resolutions of unbounded complexes*, Compositio Mathematica, 1988, [published paper](https://www.numdam.org/item/CM_1988__65_2_121_0/). Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “The Derived Category”.

- [Adopted specification](../../roadmap/CategoryTheory/homological-algebra/homotopy-and-derived-categories/unbounded-resolution-methods.md)

## tensor

### Balanced derived tensor

Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, 1956, [book](https://doi.org/10.1515/9781400883844), tensor product and Hom. Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, derived categories and derived functors. Spaltenstein, the published paper above.

- [Adopted specification](../../roadmap/CategoryTheory/homological-algebra/complexes-and-homology/derived-balanced-tensor-hom.md)

## limits

### Derived limits and completion

Weibel, the book above, “Spectral Sequences” and “The Derived Category”. The Stacks Project, “Cohomology on a category”, “Cohomology of modules”, “Derived Completion” and “Derived completion for Noetherian rings”, at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`; the adopted scope records its verified public source locators.

- [Adopted specification](../../roadmap/CategoryTheory/homological-algebra/resolutions-and-derived-functors/derived-inverse-systems-and-completion.md)

## cyclic

### Mixed and cyclic completion

Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998, [Cyclic Homology of Algebras](https://doi.org/10.1007/978-3-662-11389-9_2) and [Variations on Cyclic Homology](https://doi.org/10.1007/978-3-662-11389-9_5). Weibel, “Hochschild and Cyclic Homology”.

- [Adopted specification](../../roadmap/CategoryTheory/homological-algebra/complexes-and-homology/mixed-complexes/cyclic-totalization-methods.md)

## bar

### Ordinary bar and cobar

Jean-Louis Loday and Bruno Vallette, *Algebraic Operads*, Springer, 2012, [book](https://doi.org/10.1007/978-3-642-30362-3), “Twisting Morphisms”. Weibel, “Simplicial Methods in Homological Algebra”.

- [Adopted specification](../../roadmap/CategoryTheory/homological-algebra/homotopy-and-derived-categories/dg-twisting-and-bar-cobar.md)

## hochschild

### Hochschild models, Morita and excision

Loday, [Hochschild Homology](https://doi.org/10.1007/978-3-662-11389-9_1) and [Cyclic Homology of Algebras](https://doi.org/10.1007/978-3-662-11389-9_2). Weibel, “Hochschild and Cyclic Homology”. Georg Tamme, *Excision in algebraic K-theory revisited*, Compositio Mathematica, 2018, [published paper](https://doi.org/10.1112/S0010437X18007236). The adopted scope distinguishes Tor-unital derived excision from ordinary bar-acyclicity.

- [Adopted specification](../../roadmap/CategoryTheory/homological-algebra/complexes-and-homology/derived-hochschild-morita-excision.md)

## harrison

### Harrison and Eulerian operations

Loday, [Operations on Hochschild and Cyclic Homology](https://doi.org/10.1007/978-3-662-11389-9_4). Michael Barr, *Harrison homology, Hochschild homology and triples*, Journal of Algebra, 1968, [published paper](https://doi.org/10.1016/0021-8693%2868%2990062-8).

- [Adopted specification](../../roadmap/CategoryTheory/homological-algebra/complexes-and-homology/shuffle-hodge-harrison-methods.md)

## cotangent

### Cotangent models and transitivity

Daniel Quillen, *On the (co-)homology of commutative rings*, Proceedings of Symposia in Pure Mathematics, 1970, [published paper](https://doi.org/10.1090/pspum/017/0257068). Weibel, “Simplicial Methods in Homological Algebra”. Srikanth B. Iyengar, *André–Quillen homology of commutative algebras*, Contemporary Mathematics, 2007, [published chapter](https://doi.org/10.1090/conm/436/08410).

- [Adopted specification](../../roadmap/RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/cotangent-and-deformation-methods.md)

## lie

### Lie ideal filtrations

Cartan and Eilenberg, the book above, “Lie Algebras” and “Extensions”. Weibel, “Lie Algebra Homology and Cohomology”. G. S. Rinehart, *Differential forms on general commutative algebras*, Transactions of the American Mathematical Society, 1963, [published paper](https://doi.org/10.1090/S0002-9947-1963-0154906-3).

- [Adopted specification](../../roadmap/Algebra/nonassociative-algebras/lie-coefficient-and-ideal-filtration-methods.md)

## Boundary coverage

| Area | Coverage | Evidence |
| --- | --- | --- |
| Unbounded models | DECOMPOSED | [K-flat complexes and balanced tensor acyclicity](../../roadmap/CategoryTheory/homological-algebra/resolutions-and-derived-functors/general-models-and-comparisons/k-flat-complexes.md) and the other targets in its chapter section. |
| Derived limits and completion | DECOMPOSED | [Roos cohomology computes derived limits](../../roadmap/CategoryTheory/homological-algebra/resolutions-and-derived-functors/general-models-and-comparisons/roos-derived-limit-comparison.md) and the other targets in its chapter section. |
| Mixed and cyclic models | DECOMPOSED | [The product model of negative cyclic chains](../../roadmap/CategoryTheory/homological-algebra/resolutions-and-derived-functors/general-models-and-comparisons/negative-cyclic-product-model.md) and the other targets in its chapter section. |
| DG bar and cobar | DECOMPOSED | [The ordinary reduced DG bar coalgebra](../../roadmap/CategoryTheory/homological-algebra/resolutions-and-derived-functors/general-models-and-comparisons/ordinary-reduced-bar.md) and the other targets in its chapter section. |
| Hochschild models and excision | DECOMPOSED | [Derived Hochschild homology with a genuine bimodule](../../roadmap/CategoryTheory/homological-algebra/resolutions-and-derived-functors/general-models-and-comparisons/derived-hochschild-bimodule-object.md) and the other targets in its chapter section. |
| Harrison and cotangent models | DECOMPOSED | [Eulerian splitting of normalized Hochschild chains](../../roadmap/CategoryTheory/homological-algebra/resolutions-and-derived-functors/general-models-and-comparisons/eulerian-hochschild-splitting.md) and the other targets in its chapter section. |
| Lie ideal filtrations | DECOMPOSED | [The quotient Lie action on ideal homology](../../roadmap/CategoryTheory/homological-algebra/resolutions-and-derived-functors/general-models-and-comparisons/lie-ideal-quotient-action.md) and the other targets in its chapter section. |

DECOMPOSED records a planning decomposition, not implementation or proof acceptance. The existing broad guides still contain further expansion work. No statement or proof is marked formalized by this update.
