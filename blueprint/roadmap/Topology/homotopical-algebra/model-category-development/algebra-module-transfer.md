# Transfer to operadic algebras and modules

Let C be a complete and cocomplete closed symmetric monoidal model category with tensor preserving the required colimits separately. For a small set of colors and a tensor operad O, construct the profilewise coinvariant monad, including empty profiles, and the free/forgetful adjunction for Alg_O(C). Prove transfer from the actual smallness and free-cell acyclicity criteria. Distinguish full model structures from semi-model structures and prove the specified underlying weak-equivalence and fibration classes.

## Depends on

- [Stable models for general T-spectra](stable-spectrum-models.md)
- [Functorial factorization and replacement](functorial-replacements.md)
- [Closed symmetric monoidal stable structure](stable-monoidal-structure.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **7.1** Provide model structures on associative unital algebra objects and on algebras over an admissible operad, including colored operads where needed.

- **7.2** Include the free/forgetful adjunction and criteria such as the monoid axiom or the appropriate operadic cell conditions.

- **7.3** transfer produces model category axioms, factorizations, and the specified underlying weak equivalences/fibrations.

- **7.4** State clearly when the theorem produces a full model structure and when it produces a semi-model structure.

- **7.5** Provide producers of the source-smallness and cell-closure inputs for the intended spectrum models, alongside the existing conditional transfer machinery.

## Source-specific criteria

### Tensor operadic monads and created colimits

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

Let W be a small set of colors and O a W-colored tensor operad, with symmetric actions, substitution, units and all finite profiles, including empty profiles. Alg_O(C) means algebras with operations O(c_1,...,c_n;c) tensor A(c_1) tensor ... tensor A(c_n) -> A(c); it does not mean algebras using categorical-product powers.

Then the profilewise coinvariant construction O circle (-) is a monad on C^W, with the actual operad substitution and units. Its Eilenberg–Moore category is the tensor operadic algebra category and has the free/forgetful adjunction; the forgetful functor creates filtered colimits and reflexive coequalizers. The associative specialization is the tensor-word free monoid construction, including its degree-zero unit summand.

### Common regular free-source ranks

Let F:C->D be left adjoint to U:D->C, with the relevant filtered colimits in both categories. Fix a regular cardinal kappa such that U preserves kappa-filtered colimits and all chosen generating domains and codomains in C are kappa-presentable.

For a common-rank producer, assume C locally presentable and the generating source/target family small; choose a regular common upper rank of their actual presentability ranks. For tensor operadic algebras use the free adjunction and filtered-colimit creation just constructed.

Then every corresponding free source/target is kappa-presentable in D and hence small relative to each actual free-cell class. The produced regular bound supplies the original source-smallness data for both transferred generator families, without replacing the original I/J maps.

### Compact closed-chain free-source smallness

Use the actual pointed-CGWH free/evaluation spectrum adjunction F_n left adjoint to Ev_n, and the original compact realized boundary/horn generating domains K. Retain the chosen realized-generator cardinal and caller ordinal bottom.

The relevant ordinal diagrams are well-order continuous; the actual evaluated maps of free-cell attachments and their algebra/module filtrations are closed inclusions. Evaluation and the structured forgetful functor create the specified continuous colimits. Closed inclusions are preserved by the actual pointed tensor, finite symmetry quotients, pushouts, coproducts and transfinite histories used here.

Then Hom(F_n K,-) preserves those same colimits by adjunction. The corresponding free module/algebra sources satisfy the original relative-source smallness conditions along their actual cell histories. No new universe collapse, local-presentability premise, or replacement of the supplied diagrams is introduced.

### Associative tensor-word pushout filtration

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

Let A be an associative unital monoid in C, f:K->L an actual arrow, and Free(K)->A an attaching map.

Then the underlying map from A to A coproduct_(Free K) Free L has the actual countable tensor-word filtration. Each successor is a pushout of the word cube built from iterated pushout products of f with arbitrary A tensor factors, with its original attaching maps and endpoint colimit retained.

### Colored enveloping-operad attachment filtration

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

Let W be a small set of colors and O a W-colored tensor operad, with symmetric actions, substitution, units and all finite profiles, including empty profiles. Alg_O(C) means algebras with operations O(c_1,...,c_n;c) tensor A(c_1) tensor ... tensor A(c_n) -> A(c); it does not mean algebras using categorical-product powers.

Let A be an O-algebra and let x:X->X-prime be an actual color-indexed attachment, with its map from the free O-algebra on X to A.

Then the underlying pushout arrow is a transfinite composition of cobase changes of Env(O,A)_(s,w) tensor_(Sigma_s) box_r x_r^(box |s^-1(r)|), over the actual finite profiles s and output colors w. The empty-profile data and original equivariance/attachment maps are retained.

### Acyclic equivariant cellular closure

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

Fix small generating cofibration and generating trivial-cofibration sets I and J, with trivial fibrations I-injective and fibrations J-injective.

For every finite family of trivial cofibrations x_r, every finite multiplicity tuple n_r>=1, and every object Y with an action of product_r Sigma_(n_r), require Y tensor_(product Sigma_(n_r)) box_r(x_r^(box n_r)) to be a couniversal weak equivalence, equivalently an acyclic h-cofibration: every cobase change is a weak equivalence. The nonacyclic version, when used, requires the analogous maps for cofibrations to be h-cofibrations, meaning their cobase-change functors preserve weak equivalences.

Admissible generation means that the domains and codomains of chosen generating cofibrations are small relative to cell(Y tensor_(product Sigma_(n_r)) box_r(x_r^(box n_r))) for all finite families of cofibrations x_r and all equivariant Y. Strong admissible generation means that these sources and targets are compact relative to those same cell classes.

For the transfinite step, assume either closure of weak equivalences under the relevant continuous transfinite composites, or left properness together with strong admissible generation. Use the actual cellular closure, including arbitrary equivariant coefficients.

Then the full transfinite closure of the displayed enveloping-operad attachment maps for trivial x_r consists of weak equivalences. In the nonsymmetric tensor-word specialization, h-monoidality with transfinite closure of acyclic h-cofibrations produces the monoid axiom itself.

### Full associative algebra transfer

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

Fix small generating cofibration and generating trivial-cofibration sets I and J, with trivial fibrations I-injective and fibrations J-injective.

The domains of the actual free images of I and J are small relative to the corresponding free-I-cell and free-J-cell maps, respectively. Small means preservation by the corresponding covariant Hom functor of continuous ordinal colimits above a specified regular rank; retain those actual diagrams and maps.

Assume the cellular closure of maps j tensor X, where j is any trivial cofibration and X is any object, under coproducts, cobase change and transfinite composition consists of weak equivalences.

The tensor-word free algebra monad preserves filtered colimits; the target has the required complete/cocomplete algebra structure.

Then associative unital monoids admit the transferred full cofibrantly generated model structure: weak equivalences and fibrations are the underlying ones, cofibrations are the left lifting class against underlying trivial fibrations, and the two actual free generator families give complete functorial factorizations of all arrows.

### Full colored tensor-operadic transfer

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

For the adopted Pavlov--Scholbach admissibility source, the monoidal-model requirement is the three pushout-product laws for the same selected model and tensor. The source explicitly omits the unit axiom (Pavlov–Scholbach, arXiv:1410.5675v4). Hovey and native model constructions retain their separately stated unit-replacement conditions; a positively noncofibrant tensor unit is not assumed cofibrant here.

Let W be a small set of colors and O a W-colored tensor operad, with symmetric actions, substitution, units and all finite profiles, including empty profiles. Alg_O(C) means algebras with operations O(c_1,...,c_n;c) tensor A(c_1) tensor ... tensor A(c_n) -> A(c); it does not mean algebras using categorical-product powers.

For every nonempty finite family of trivial cofibrations x_r, every finite multiplicity tuple n_r>=1, and every object Y with an action of product_r Sigma_(n_r), require Y tensor_(product Sigma_(n_r)) box_r(x_r^(box n_r)) to be a couniversal weak equivalence, equivalently an acyclic h-cofibration: every cobase change is a weak equivalence. The nonacyclic version, when used, requires the analogous maps for cofibrations to be h-cofibrations, meaning their cobase-change functors preserve weak equivalences.

Admissible generation means that the domains and codomains of chosen generating cofibrations are small relative to cell(Y tensor_(product Sigma_(n_r)) box_r(x_r^(box n_r))) for all finite families of cofibrations x_r and all equivariant Y. Strong admissible generation means that these sources and targets are compact relative to those same cell classes.

Assume either (a) C is combinatorial and weak equivalences are closed under transfinite composition, or (b) C is tractable and admissibly generated, with tractability and admissible generation having the explicit meanings just given. Tractability means local presentability and cofibrant generation, with the (trivial) cofibrations generated, under weak saturation, by maps with cofibrant sources. Quasitractability refers to the latter cofibrant-source condition alone.

A separate native topological spectrum instance uses the specified positive R-module model. Alternatively let C be closed symmetric monoidal, h-monoidal and flat, cellular, cofibrantly generated, quasitractable and strongly admissibly generated. H-monoidality means that for every cofibration i and every object Y, Y tensor i is an h-cofibration (its cobase-change functor preserves weak equivalences); when i is trivial, all cobase changes of Y tensor i are weak equivalences. Flatness means that y box i is a weak equivalence for every weak equivalence y and every cofibration i; in particular, tensor with a cofibrant object preserves arbitrary weak equivalences. Use the projective models on finite-group objects, and require each underlying degree R_n to be cofibrant. Cellularity includes the specified relative-smallness/compactness inputs and effective-monomorphism condition. In pointed CGWH the source producer uses compact generating domains and actual closed inclusions, including the pointed smash/quotient closure; it does not assert local presentability, combinatoriality or pretty smallness. Admissible generation means that the domains and codomains of chosen generating cofibrations are small relative to cell(Y tensor_(product Sigma_(n_r)) box_r(x_r^(box n_r))) for all finite families of cofibrations x_r and all equivariant Y. Strong admissible generation means that these sources and targets are compact relative to those same cell classes. This actual closed-cell source-smallness/acyclicity route replaces the nonexistent combinatorial/pretty-small hypothesis.

Then Alg_O(C) admits a full transferred cofibrantly generated model structure with underlying weak equivalences/fibrations and complete functorial free-I/free-J factorizations. For an external enriched operad, the same conclusion holds when its coefficient tensors with the generator pushout products satisfy the literal acyclic cellular-closure criterion; no claim that tensoring with a noncofibrant positive unit is left Quillen is needed.

### Precisely restricted semi-model transfer

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

Fix small generating cofibration and generating trivial-cofibration sets I and J, with trivial fibrations I-injective and fibrations J-injective.

Let W be a small set of colors and O a W-colored tensor operad, with symmetric actions, substitution, units and all finite profiles, including empty profiles. Alg_O(C) means algebras with operations O(c_1,...,c_n;c) tensor A(c_1) tensor ... tensor A(c_n) -> A(c); it does not mean algebras using categorical-product powers.

The underlying W-colored symmetric sequence of O is cofibrant in the projective profile/action model, including its nullary entries. Use the actual free/forgetful adjunction with bicomplete algebras and preservation by the forgetful functor of colimits over nonempty ordinals. The actual free-I domains are small relative to free-I cells; the actual free-J domains are small relative to free-J cell maps whose source has cofibrant underlying W-object. These are the ordinary free-cell relative-smallness conditions of the semi-model transfer.

For this transfer, the monoidal model condition is the pushout-product axiom of White–Yau Definition 2.1.1; Section 5.4 imposes no unit axiom. Theorem 6.3.1 in the pinned v2 source does not require cofibrant domains of I. Retain the stated semi-model convention and handle the empty color set separately.

Then Alg_O(C) is a cofibrantly generated semi-model category over C^W with underlying weak equivalences and fibrations. Cofibrant algebras are underlying cofibrant, and their cofibrations with cofibrant source are underlying cofibrations. The acyclic-cofibration/fibration factorization and corresponding lifting assertion carry the source-cofibrancy restrictions of a semi-model structure; they are not promoted to unrestricted full model axioms.

### Related source criteria

- See [left bousfield localization](left-bousfield-localization.md#source-specific-criteria).

## References

- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Theorem 3.8: https://arxiv.org/pdf/1410.5675v4
- White–Yau, *Homotopical Adjoint Lifting Theorem*, Definitions 3.3.1–3.3.2 and Proposition 3.3.3: https://arxiv.org/pdf/1606.01803
- Schwede–Shipley, *Algebras and modules in monoidal model categories*, Lemma A.3 and Remark A.5: https://arxiv.org/pdf/math/9801082
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Theorem 5.11, smallness paragraph: https://arxiv.org/pdf/1410.5675v4
- Pavlov–Scholbach, *Homotopy theory of symmetric powers*, Section 7.5, Definition 7.5.1 and Proposition 7.5.4: https://arxiv.org/pdf/1510.04969
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Appendix: Lemmas 9.1 and 9.3: https://arxiv.org/pdf/1410.5699
- Schwede–Shipley, *Algebras and modules in monoidal model categories*, Remark A.5: https://arxiv.org/pdf/math/9801082
- Schwede–Shipley, *Algebras and modules in monoidal model categories*, Lemma 5.2 and its tensor-cube proof: https://arxiv.org/pdf/math/9801082
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Proposition 5.7 and equation (5.12): https://arxiv.org/pdf/1410.5675v4
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Lemma 5.10 and proof of Theorem 5.11: https://arxiv.org/pdf/1410.5675v4
- Pavlov–Scholbach, *Homotopy theory of symmetric powers*, Lemma 3.2.3: https://arxiv.org/pdf/1510.04969
- Pavlov–Scholbach, *Homotopy theory of symmetric powers*, Propositions 7.5.3–7.5.4: https://arxiv.org/pdf/1510.04969
- Schwede–Shipley, *Algebras and modules in monoidal model categories*, Theorem 3.1(3), with scalar R equal to the unit; Lemma A.3: https://arxiv.org/pdf/math/9801082
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Theorem 5.11 and Remark 5.13: https://arxiv.org/pdf/1410.5675v4
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Theorem 4.1 and Appendix Lemmas 9.1/9.3: https://arxiv.org/pdf/1410.5699
- White–Yau, *Bousfield localization and algebras over colored operads*, arXiv:1503.06720v2, October 5, 2015, Theorem 6.3.1, page 41; Sections 2.1/5.4, Theorem 2.2.2 and Proposition 5.4.3 supply its standing conditions and proof: pinned source. https://arxiv.org/abs/1503.06720v2
- White–Yau, *Bousfield localization and algebras over colored operads*, arXiv:1503.06720v2, October 5, 2015, Theorem 6.2.3, page 38, for the distinct entrywise-cofibrant variant: pinned source and additional orbit condition. https://arxiv.org/abs/1503.06720v2
- Spitzweck, *Operads, Algebras and Modules in General Model Categories*, Theorem 5; Definition 1 and Theorem 4 for distinct restrictions: https://arxiv.org/pdf/math/0101102
