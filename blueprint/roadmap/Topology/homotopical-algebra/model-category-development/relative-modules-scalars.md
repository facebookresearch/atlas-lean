# Relative tensor, Hom and change of scalars

For admissible algebra objects, develop left modules, right modules and bimodules, derived relative tensor and internal Hom. Prove the derived tensor-Hom adjunction, associativity and units, and identify bar constructions computing relative tensor under their cofibrancy conditions. Algebra maps give extension/restriction-of-scalars Quillen adjunctions and coherent derived composition. Weak equivalences of algebras yield module equivalences only with the required cofibrancy or flatness hypotheses.

## Depends on

- [Closed symmetric monoidal stable structure](stable-monoidal-structure.md)
- [Transfer to operadic algebras and modules](algebra-module-transfer.md)
- [Replacement preserving algebraic structure](structured-replacements.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **11.1** Provide left modules, right modules, and bimodules over admissible algebra objects, including derived relative tensor and internal Hom.

- **11.2** expose the derived tensor–Hom adjunction, associativity and unit comparisons, functoriality, and bar constructions computing relative tensor under stated hypotheses.

- **11.3** For an algebra map, provide extension/restriction-of-scalars Quillen adjunctions and derived composition laws.

- **11.4** Prove invariance under weak equivalence of algebras with the required cofibrancy/flatness assumptions.

## Source-specific criteria

### All module orientations and their transferred models

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

Fix small generating cofibration and generating trivial-cofibration sets I and J, with trivial fibrations I-injective and fibrations J-injective.

Assume the cellular closure of maps j tensor X, where j is any trivial cofibration and X is any object, under coproducts, cobase change and transfinite composition consists of weak equivalences.

Let A be an associative unital monoid. Its tensor monad preserves filtered colimits, and the actual free module images of I/J have the required relative-source smallness. For an (A,B)-bimodule model require the same source/cell conditions for the tensor monad of A tensor B-opposite. For a fixed underlying-cofibrant scalar the required trivial tensor-cell closure follows from the pushout-product axiom without the global monoid axiom.

Then the specified left A-module, right A-module and (A,B)-bimodule categories have full transferred cofibrantly generated models, with underlying weak equivalences/fibrations and actual free-generator factors. When A is commutative, use the actual commutative module tensor as the monoidal structure under the separate unit/flatness inputs where needed.

### Relative tensor as a Quillen bifunctor

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

Use the transferred module/bimodule models and their actual free generating cells. In the cofibrant-unit sufficient route, C has cofibrant tensor unit; the relevant scalar algebras have cofibrant underlying objects and cofibration unit maps, and all required tensors preserve the actual coequalizers/equalizers.

For a commutative scalar A use the specified balanced module tensor and internal Hom. For arbitrary associative scalars use the balanced tensor of bimodules and the corresponding right/left relative tensor and internal-Hom adjunction. The regular bimodule is not assumed cofibrant as a module over A tensor A-opposite. A different noncofibrant-unit spectral route must supply its actual flatness and replacement-unit producer.

Then the actual relative tensor is a Quillen bifunctor under these sufficient generator hypotheses and induces the natural derived tensor–Hom adjunction. The specified associator/unit maps induce coherent derived associativity and unit comparisons for composable bimodules. Over a commutative scalar the derived module category is closed symmetric monoidal, with the actual derived unit and symmetry.

### Actual two-sided bar realization

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

Let A be an associative algebra with cofibrant underlying object and cofibration unit, and M a cofibrant right A-module and N a cofibrant left A-module with underlying cofibrant objects in the chosen sufficient route. Use the transferred module models, their actual free cells, and enriched realization that computes homotopy colimits of Reedy-cofibrant simplicial objects.

Alternatively, in EKMM S-modules use a cell right A-module M and any left A-module N; the source proves the actual relative tensor is homotopically correct on that side. A q-cofibrant S-algebra A supplies properness for its bar.

Then the specified simplicial bar with q-terms M tensor A^(tensor q) tensor N and the actual action/multiplication/unit faces and degeneracies is naturally equivalent after derived realization to M tensor_A-derived N. The augmentation comparison is proved, not assumed. The computation is natural in module maps and compatible with bimodule actions.

### Extension of scalars and its derived composition

Let f:A->B be an actual associative algebra map in the chosen monoidal category. Use the full transferred A/B-module models with weak equivalences and fibrations created in the underlying category, and the actual balanced extension/restriction adjunction.

Then B tensor_A (-) is left Quillen and restriction is right Quillen. The derived adjunction has natural units/counits. For A->B->D, D tensor_B-derived (B tensor_A-derived M) is naturally equivalent to D tensor_A-derived M; identity and composition comparisons satisfy the actual coherence laws.

### Relative flatness and weak-algebra invariance

Let f:A->B be a weak equivalence of associative algebras and use the full created module models. For every cofibrant left A-module M require that (- tensor_A M) carries every underlying weak equivalence of right A-modules to a weak equivalence. This is the explicit relative flatness criterion.

For a conventional producer use a base model with h-monoidality, flat tensor on cofibrant generator coefficients, and the required transfinite weak-equivalence closure. Prove the relative flatness by free-module cell induction. In the listed classical ordinary/positive spectrum models the source supplies this producer directly.

Then extension/restriction along f is a Quillen equivalence and its derived unit on a cofibrant M is the actual weak-equivalence map M=A tensor_A M -> B tensor_A M. Thus the module theory is invariant under f with these stated flatness conditions, and the equivalence respects derived composition.

### Related source criteria

- See [diagram models realization](diagram-models-realization.md#source-specific-criteria).
- See [structured replacements](structured-replacements.md#source-specific-criteria).

## References

- Schwede–Shipley, *Algebras and modules in monoidal model categories*, Theorem 3.1(1)–(2), Remark 3.2 and Lemma A.3: https://arxiv.org/pdf/math/9801082
- Spitzweck, *Operads, Algebras and Modules in General Model Categories*, Theorem 6 for operadic modules via the enveloping algebra: https://arxiv.org/pdf/math/0101102
- Schwede–Shipley, *Algebras and modules in monoidal model categories*, Theorem 3.1(2) and module pushout-product proof: https://arxiv.org/pdf/math/9801082
- Hovey, *Model Categories*, Theorem 4.3.2: https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf
- Lurie, *Higher Algebra*, September 18, 2017, Theorem 4.4.2.8, PDF pages 576–577. [Manuscript](https://www.math.ias.edu/~lurie/papers/HA.pdf).
- Elmendorf–Kriz–Mandell–May, *Rings, Modules, and Algebras in Stable Homotopy Theory*, Chapter III, Section 3; Chapter IV, Section 3: https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/EKMM.pdf
- Elmendorf–Kriz–Mandell–May, *Rings, Modules, and Algebras in Stable Homotopy Theory*, Chapter IV, Definition 7.2 and Propositions 7.5–7.6: https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/EKMM.pdf
- Elmendorf–Kriz–Mandell–May, *Rings, Modules, and Algebras in Stable Homotopy Theory*, Chapter XII, Lemma 1.2, and Chapter X realization results: https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/EKMM.pdf
- Schwede–Shipley, *Algebras and modules in monoidal model categories*, Proof of Theorem 3.3: https://arxiv.org/pdf/math/9801082
- Elmendorf–Kriz–Mandell–May, *Rings, Modules, and Algebras in Stable Homotopy Theory*, Chapter III, Section 4: https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/EKMM.pdf
- Lurie, *Higher Algebra*, September 18, 2017, Section 4.6.2, Proposition 4.6.2.17, PDF page 627. [Manuscript](https://www.math.ias.edu/~lurie/papers/HA.pdf).
- Schwede–Shipley, *Algebras and modules in monoidal model categories*, Theorem 3.3: https://arxiv.org/pdf/math/9801082
- Schwede–Shipley, *Equivalences of monoidal model categories*, Theorem 6.1(2), and Theorem 7.2 with its proof: https://arxiv.org/pdf/math/0209342
- Pavlov–Scholbach, *Homotopy theory of symmetric powers*, The transfer/flatness and compact-generation results in Sections 5 and 7.5: https://arxiv.org/pdf/1510.04969
