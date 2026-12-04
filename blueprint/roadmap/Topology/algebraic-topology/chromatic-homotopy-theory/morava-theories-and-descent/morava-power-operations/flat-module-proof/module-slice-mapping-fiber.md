# Mapping fibers in the specified module slice

Work in the specified EKMM E-module topological model. Let M be fibrant and let (F,f),(G,g) be cofibrant/fibrant objects of the slice Mod_E/M. For a chosen map u:F→G over M, the slice mapping space is the fiber over f of Map_E(F,G)→Map_E(F,M), a homotopy fiber by the actual topological model axiom. Its based homotopy classes identify with maps Sigma^rF→K_g, where K_g is the derived fiber of g, for r≥0; at r=0 this is the affine difference identification determined by u. The resulting long exact sequence is the stable mapping-fiber sequence.

## Proof sketch

Cofibrancy of F and the model fibration g:G→M give the mapping-space Serre fibration by SM7. The actual slice morphism condition is precisely its fiber over f. The derived function module sends the fiber sequence K_g→G→M to a mapping-spectrum fiber sequence. Using u translates the affine fiber at f to the zero fiber, naturally under postcomposition over M. Taking infinite-loop mapping spaces and their homotopy groups gives the stated stable sequence, including the difference of two slice maps at r=0. This uses cofibrant/fibrant objects and actual model mapping spaces, not the false claim that every structure map of a projectively cofibrant diagram is a cofibration.

## Depends on

- [The EKMM category of modules over an S-algebra](../../../../stable-homotopy-theory/ekmm-topological-module-model/ekmm-r-module-category.md)
- [The topological enrichment of EKMM modules](../../../../stable-homotopy-theory/ekmm-topological-module-model/ekmm-module-topological-enrichment.md)
- [The topological model structure on EKMM R-modules](../../../../stable-homotopy-theory/ekmm-topological-module-model/ekmm-module-topological-model-structure.md)
- [Module spectra over a ring spectrum](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)

## Proof depends on

- [A topological model category](../../../../../../CategoryTheory/enriched-categories/topological-categories/topological-model-category.md)

## Expansion

actual EKMM mapping-space/derived-function-module comparison in the named model: Source-specific model route retained; Rootmodel/enrichment proof ancestors remain genuine until admitted..

## Sources

- Elmendorf–Kriz–Mandell–May, Rings, Modules and Algebras in Stable Homotopy Theory, AMS Surveys47(1997). — [source edition](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), VII§§1–2,pp128–132,function modules and enrichment; VII Definition4.2/(4.3),pp140–141,andCorollary4.8,pp142–143.
- C. Rezk, The congruence criterion for power operations in Morava E-theory, HHA11(2)(2009)327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), §3.2 and Proposition3.7,pp333,336,the module mapping/slice context.
