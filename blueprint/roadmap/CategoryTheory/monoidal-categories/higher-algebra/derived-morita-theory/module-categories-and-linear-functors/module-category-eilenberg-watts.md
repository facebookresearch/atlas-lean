# Eilenberg–Watts for general monoidal infinity-category modules

Fix U contained in V contained in W. Let C be a U-presentable monoidal infinity-category
in V whose tensor preserves U-small colimits separately. For associative algebras A,B in
C, evaluation F↦F(A) gives an equivalence of full infinity-categories
Fun_C^L(LMod_A(C),LMod_B(C))≃Bimod_(B,A)(C), with inverse N↦N⊗_A−. Fun_C^L consists of
strong right-C-linear functors preserving U-small colimits; it retains module-compatible
noninvertible natural transformations. Functor categories are formed in W. Symmetry,
stability and compact generation are not hypotheses.

## Proof sketch

Linearity transports F’s image of the regular right-A action into a left-B/right-A
action on N=F(A). Resolve M by its augmented free-A bar: B_n(M)=A⊗A^tensor n⊗U(M).
Applying F, its colimit preservation and F(A⊗X)≃N⊗X identify F(M) with |N⊗A^tensor
n⊗U(M)|=N⊗_A M. Conversely N⊗_A A≃N by the split bar. These comparisons are natural for
full module-compatible transformations; applying the same bar formulas to parametrized
functors over [n] retains every higher transformation and yields inverse functors of
full infinity-categories.

## Depends on

- [Linear functor between right module infinity-categories](../monoidal-categories-and-algebras/linear-functor-between-module-categories.md)
- [Bimodule object in higher algebra](../tensor-products-and-bimodules/bimodule-object.md)
- [Left modules are bimodules with the unit as right algebra](../tensor-products-and-bimodules/left-module-unit-bimodule-comparison.md)
- [Relative tensoring by a bimodule is a colimit-preserving linear functor](../tensor-products-and-bimodules/bimodule-relative-tensor-linear-functor.md)
- [Presentable infinity-category](../../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presentable-infinity-category.md)

## Proof depends on

- [A monadic adjunction resolves every object by its free bar construction](../../../../higher-categories/infinity-category-theory/adjunctions-and-monadicity/monadic-free-bar-resolution.md)
- [Relative tensor product with the regular algebra is the identity](../tensor-products-and-bimodules/relative-tensor-unit.md)
- [Colimits in functor infinity-categories are pointwise](../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Rune Haugseng, The higher Morita category of En-algebras, Geometry & Topology 21 (2017), DOI 10.2140/gt.2017.21.1631 — [checked edition](https://arxiv.org/pdf/1412.8459v3), Corollary 4.49, general free/monadic fixed bimodules; Lemma 4.19 and Proposition 4.53, coherent relative tensor.
- Dennis Gaitsgory and Nick Rozenblyum, A Study in Derived Algebraic Geometry, Volume I, Mathematical Surveys and Monographs 221, AMS (2017), Chapter I.1 — [checked edition](https://people.mpim-bonn.mpg.de/gaitsgde/Book/HA.pdf), §§3.5.4–3.7.8, coherent modules and free-bar reconstruction.
- Rune Haugseng, Bimodules and natural transformations for enriched infinity-categories, Homology, Homotopy and Applications 18(1) (2016), pp.71–98, DOI 10.4310/hha.2016.v18.n1.a 5 — [checked edition](https://intlpress.com/site/pub/files/_fulltext/journals/hha/2016/0018/0001/HHA-2016-0018-0001-a005.pdf), Definitions 7.1–7.2 and Proposition 7.3, all parametrized natural transformations.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Lemma 6.1.3.16, split realization.
