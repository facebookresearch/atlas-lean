# Cohesive adjoint strings, modal absorption and pushout/pullback adjunctions

The modules below state ordinary categorical results about adjacent adjunctions, modal
absorption, pointed endofunctors, idempotent and left-exact modalities, cohesive adjoint strings
and adjunctions built from chosen pushouts and pullbacks. The table gives the scope of each.

| ATLAS production module | Scope |
| --- | --- |
| `MathlibExt/CategoryTheory/Adjunction/AdjacentBeta.lean` | Composite transposition followed by the adjacent counit |
| `MathlibExt/CategoryTheory/Adjunction/ModalAbsorption.lean` | Reflection/coreflection absorption and pointwise fixed-object criteria |
| `MathlibExt/CategoryTheory/Adjunction/PushoutPullback.lean` | Hom equivalence from chosen squares and compatible pairs of legs |
| `MathlibExt/CategoryTheory/Adjunction/PushoutPullbackFunctor.lean` | Naturality, unit/counit legs and conjugate mates |
| `MathlibExt/CategoryTheory/Cohesive/Basic.lean` | Ordinary adjoint quadruple with product-preserving pieces and fully faithful discrete embedding |
| `MathlibExt/CategoryTheory/Cohesive/WithLeftExactModality.lean` | A cohesive adjoint string paired with a chosen left-exact modality |
| `MathlibExt/CategoryTheory/Cohesive/Modal/Absolute.lean` | Shape, flat and sharp idempotence; four absorption isomorphisms; sharp left exactness |
| `MathlibExt/CategoryTheory/Limits/ReflectsPullbackIsomorphisms.lean` | Conservative pullback base change and an arbitrary chosen square |
| `MathlibExt/CategoryTheory/Monad/CoherentUnit.lean` | Idempotent monad with multiplication inverse to the image unit |
| `MathlibExt/CategoryTheory/Monad/LeftExactModality.lean` | Left-exact pointed data, factorization of maps into modal objects through the unit, and both monad presentations |
| `MathlibExt/CategoryTheory/PointedEndofunctor.lean` | Factorization under an invertible target unit and source-local coherence |

## Mathematical scope

The cohesion references are F. W. Lawvere, *Axiomatic cohesion*,
*Theory and Applications of Categories* 19 (2007), no. 3, 41–49,
[Definition 2, printed pages 43–44](https://tac.mta.ca/tac/volumes/19/3/19-03.pdf), and
U. Schreiber, *Differential cohomology in a cohesive infinity-topos*,
[arXiv:1310.7930v1](https://arxiv.org/abs/1310.7930v1), Definition 3.4.1,
Remark 3.4.2 and Definition 3.4.4.

`CohesiveStructure` records the ordinary adjoint-quadruple, finite-product-preservation and
full-faithfulness fragment. Lawvere's full definition additionally requires Cartesian-closed
extensive categories, parameterized-power continuity and a Nullstellensatz epimorphism
condition. Schreiber's definition has infinity-topos hypotheses. Neither stronger structure
is asserted by this ordinary-category record. The codiscrete full-faithfulness result follows
from the discrete one through Mathlib's adjoint-triple equivalence.

`CohesiveWithLeftExactModality` denotes a pair of that adjoint-string data and an independent
left-exact modality. Its fields do not relate the chosen functor or unit to the cohesive
modalities. In contrast, Schreiber's differential datum in Definition 3.5.1 is an additional
geometric adjoint quadruple between cohesive infinity-toposes; Definition 3.10.1 defines the
infinitesimal modal adjoints from it. Definition 3.5.4 supplies a composite-adjunction
identification used by Proposition 3.10.3 for the comparison with ordinary shape. The neutral
chosen-modality bundle asserts none of these adjoints or compatibility comparisons.

The relative Hom construction likewise assumes the displayed mate equations and the two
outer natural Hom equivalences. Injectivity of the central transpose suffices; naturality
and surjectivity of that central map are not required. The given pushout/pullback vertices,
comparison maps and all categorical parameter objects remain inputs.
