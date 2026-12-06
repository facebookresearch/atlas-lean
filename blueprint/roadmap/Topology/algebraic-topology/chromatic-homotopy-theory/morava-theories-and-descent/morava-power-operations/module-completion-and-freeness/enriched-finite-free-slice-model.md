# The enriched finite-free slice model

In the topological model category of Morava $E$-modules over $M$, let
$\mathcal C_M$ be the full enriched subcategory on a small set of
fibrant-cofibrant representatives of all objects whose underlying
$E$-module is finite free. The flat presentation uses three comparisons:

1. A map from a finite free graded module to $\pi_*M$ killing a finite
   list of homogeneous relations factors through a finite free graded
   module in which all those relations vanish, if $\pi_*M$ is flat.
2. For flat $M$, the category $\mathcal C_M$ is homotopy filtered.
   For a sphere in a mapping space over $M$, postcomposition in the
   slice can be chosen so that the sphere extends to a disk.
3. If $F:\mathcal I\to\operatorname{Mod}_E$ is a continuous diagram
   with $\mathcal I$ homotopy filtered, the canonical map
   $\operatorname{colim}_{\pi_0\mathcal I}\pi_*F\to
   \pi_*\operatorname{hocolim}_{\mathcal I}F$ is an isomorphism.

## Depends on

- [A homotopy-filtered category enriched in spaces](homotopy-filtered-topological-category.md)
- [Flat Morava E-modules](../e-modules-and-completion/flat-morava-e-module.md)
- [Finite free Morava E-modules](../e-modules-and-completion/finite-free-morava-e-module.md)

## Proof depends on

- [Finite-free module homotopy is an equivalence](finite-free-module-homotopy-equivalence.md)
- [Finite-free module homotopy has a finite wedge realization](finite-free-module-wedge-realization.md)

## Expansion

Prove the finite-relation criterion in each parity component. Realize
its factorizations by finite wedges of shifts in the topological slice:
use the mapping fibration over the space of maps into $M$ and compare
the sphere in the fiber with its image in the total mapping space.
Handle the remaining connecting class from the base by adding a suspended
copy of the source. For the enriched colimit, construct the enriched
bar model and compare its sphere classes and relations with those in
the component-category colimit. In both mapping-space and colimit
arguments the case of two components uses $S^0$.

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, §3.7 and the proof of Proposition 3.7, p. 336 (arXiv v2 §3.13 and Proposition 3.14).
- A. D. Elmendorf, I. Kriz, M. A. Mandell, and J. P. May, [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), Mathematical Surveys and Monographs 47, American Mathematical Society, 1997, Chapter VII, Definition 4.2, equation (4.3), and Corollary 4.8, pp. 140–143, for the topological model structure and its mapping-space fibrations.
- The Stacks Project, [“Lazard’s theorem”](https://stacks.math.columbia.edu/tag/058D), Theorem 10.81.4 at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`, for the algebraic criterion.
