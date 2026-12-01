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

### Relative smallness along specified free-cell histories

Let F:C->D be left adjoint to U:D->C. For each chosen generating domain K, specify a regular smallness rank and the continuous ordinal diagrams of the corresponding free-cell class in D. Assume that U preserves these colimits and that Hom_C(K,-) preserves their images in C.

Then Hom_D(F(K),-) preserves the same colimits by the adjunction, so the corresponding free generating domain is small relative to that free-cell class. Apply the criterion separately to the free images of I and J, retaining their chosen maps and ranks. These are the relative smallness hypotheses of Schwede–Shipley, Lemma 2.3; Remark 2.4 explains why they must be checked directly when global smallness is unavailable.

In a pointed topological application, closedness of the evaluated attachment and filtration maps is part of this source condition. This criterion does not assert that arbitrary smash products or finite symmetry quotients preserve those closed inclusions.

### Closed-inclusion inputs for pointed topological sources

In compactly generated weak Hausdorff based spaces, closed inclusions are preserved by wedges, pushouts, continuous transfinite compositions and smash products (Lewis, Appendix A, Propositions A.7.1(c), A.7.3, A.7.5 and A.9.3).

If a finite group G acts continuously and preserves the basepoints, an equivariant closed inclusion A -> B induces a closed inclusion A/G -> B/G. The orbit relation is the finite union of the closed graphs of the action maps. Lewis's closed-diagonal and quotient criteria make the canonical orbit quotients weak Hausdorff; the invariant image satisfies q_B^(-1)(A/G) = A, so the quotient-square criterion gives the closed inclusion (Propositions A.3.1–A.3.2 and Lemma A.7.2).

Compact finite-CW generator endpoints are compact relative to the continuous closed-T1 inclusion chains of Hovey Proposition 2.4.2. For free diagram, module or algebra sources, apply this only after proving that evaluation or the forgetful functor creates the specified continuous colimits and that the evaluated cell maps are closed inclusions. These structural and relative-smallness statements do not supply the separate h-monoidality, weak-equivalence closure or flatness hypotheses of a transfer theorem.

### Associative tensor-word pushout filtration

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

Let A be an associative unital monoid in C, f:K->L an actual arrow, and Free(K)->A an attaching map.

Then the underlying map from A to A coproduct_(Free K) Free L has the actual countable tensor-word filtration. Each successor is a pushout of the word cube built from iterated pushout products of f with arbitrary A tensor factors, with its original attaching maps and endpoint colimit retained.

### Colored enveloping-operad attachment filtration

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

Let W be a small set of colors and O a W-colored tensor operad, with symmetric actions, substitution, units and all finite profiles, including empty profiles. Alg_O(C) means algebras with operations O(c_1,...,c_n;c) tensor A(c_1) tensor ... tensor A(c_n) -> A(c); it does not mean algebras using categorical-product powers.

Let A be an O-algebra and let x:X->X-prime be an actual color-indexed attachment, with its map from the free O-algebra on X to A.

For each output color w, Proposition 5.7 places the underlying pushout arrow in the weak saturation of Env(O,A)_(s,w) tensor_(Sigma_s) box_r x_r^(box |s^-1(r)|), where s:I->W ranges over **nonempty** finite profiles. Only colors occurring in I contribute positive multiplicities. For a single color the generators have n>=1. Nullary operations remain part of O and determine the initial O-algebra and enveloping coefficients; they do not add a zero-fold pushout-product generator to this attachment formula.

### Acyclic equivariant cellular closure

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

Fix small generating cofibration and generating trivial-cofibration sets I and J, with trivial fibrations I-injective and fibrations J-injective.

For every nonempty finite family of trivial cofibrations x_r, every finite multiplicity tuple n_r>=1, and every object Y with an action of product_r Sigma_(n_r), require Y tensor_(product Sigma_(n_r)) box_r(x_r^(box n_r)) to be a couniversal weak equivalence, equivalently an acyclic h-cofibration: every cobase change is a weak equivalence. The nonacyclic version, when used, requires the analogous maps for cofibrations to be h-cofibrations, meaning their cobase-change functors preserve weak equivalences.

Admissible generation means that the domains and codomains of chosen generating cofibrations are small relative to cell(Y tensor_(product Sigma_(n_r)) box_r(x_r^(box n_r))) for all finite families of cofibrations x_r and all equivariant Y. Strong admissible generation means that these sources and targets are compact (ℵ0-small, in Hirschhorn's relative sense) for those same cell classes.

For the transfinite step, assume either closure of weak equivalences under the relevant continuous transfinite composites, or left properness together with strong admissible generation. Use the actual cellular closure, including arbitrary equivariant coefficients.

Then the full transfinite closure of the displayed enveloping-operad attachment maps for trivial x_r consists of weak equivalences. In the nonsymmetric tensor-word specialization, h-monoidality with transfinite closure of acyclic h-cofibrations produces the monoid axiom itself.

### Full associative algebra transfer

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable. Here the monoidal-model condition is the raw pushout-product axiom of Schwede–Shipley Definition 3.1; this transfer criterion adds the monoid axiom and relative smallness, not a cofibrant tensor unit or a replacement-unit axiom.

Fix small generating cofibration and generating trivial-cofibration sets I and J, with trivial fibrations I-injective and fibrations J-injective.

The domains of the actual free images of I and J are small relative to the corresponding free-I-cell and free-J-cell maps, respectively. Small means preservation by the corresponding covariant Hom functor of continuous ordinal colimits above a specified regular rank; retain those actual diagrams and maps.

Assume the cellular closure of maps j tensor X, where j is any trivial cofibration and X is any object, under coproducts, cobase change and transfinite composition consists of weak equivalences.

The tensor-word free algebra monad preserves filtered colimits; the target has the required complete/cocomplete algebra structure.

Then associative unital monoids admit the transferred full cofibrantly generated model structure: weak equivalences and fibrations are the underlying ones, cofibrations are the left lifting class against underlying trivial fibrations, and the two actual free generator families give complete functorial factorizations of all arrows.

### Full colored tensor-operadic transfer

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

For this criterion, the monoidal-model requirement consists of the three pushout-product laws for the selected model and tensor. Pavlov–Scholbach explicitly omit the unit axiom in the published paper, Section 2, page 563. A replacement-unit axiom, when required for a separate monoidal localization or transport theorem, is stated separately; it does not mean that the tensor unit is cofibrant.

Let W be a small set of colors and O a W-colored tensor operad, with symmetric actions, substitution, units and all finite profiles, including empty profiles. Alg_O(C) means algebras with operations O(c_1,...,c_n;c) tensor A(c_1) tensor ... tensor A(c_n) -> A(c); it does not mean algebras using categorical-product powers.

For every nonempty finite family of trivial cofibrations x_r, every finite multiplicity tuple n_r>=1, and every object Y with an action of product_r Sigma_(n_r), require Y tensor_(product Sigma_(n_r)) box_r(x_r^(box n_r)) to be a couniversal weak equivalence, equivalently an acyclic h-cofibration: every cobase change is a weak equivalence. The nonacyclic version, when used, requires the analogous maps for cofibrations to be h-cofibrations, meaning their cobase-change functors preserve weak equivalences.

Admissible generation means that the domains and codomains of chosen generating cofibrations are small relative to cell(Y tensor_(product Sigma_(n_r)) box_r(x_r^(box n_r))) for all finite families of cofibrations x_r and all equivariant Y. Strong admissible generation means that these sources and targets are compact (ℵ0-small, in Hirschhorn's relative sense) for those same cell classes.

Assume one of the two alternatives of the published Theorem 5.11:

- (a) C is combinatorial, meaning locally presentable and cofibrantly generated, and weak equivalences are closed under transfinite composition.
- (b) C is admissibly generated and its cofibrations and trivial cofibrations are respectively contained in the weak saturations of cofibrations and trivial cofibrations with cofibrant sources (and hence cofibrant targets).

The published paper calls the cofibrant-source condition in (b) “tractable” (page 564), and notes that Barwick's convention additionally requires combinatoriality. The term “quasitractable” is used for the cofibrant-source condition without local presentability in the abstract-spectra paper. These conventions do not make local presentability or closure of all weak equivalences under transfinite composition an extra requirement of (b). The free-I/free-J smallness arguments in the proof of Theorem 5.11 use the chosen cofibrant-source generators and the stated admissible generation.

A separate spectrum alternative starts with a base V satisfying the raw pushout-product laws, closed symmetric monoidal structure, h-monoidality and ordinary flatness. Assume that V is cellular, cofibrantly generated, quasitractable and strongly admissibly generated, and use the projective models on finite-group objects. Here cellularity includes the original generating-domain relative smallness, generating-cofibration endpoint compactness and effective-monomorphism conditions; quasitractability is the cofibrant-source weak-generation condition. Strong admissible generation is the relative ℵ0-compactness condition on the generator endpoints just defined. H-monoidality means that Y tensor i is an h-cofibration for every cofibration i and arbitrary Y, and is an acyclic h-cofibration for trivial i. Ordinary flatness means that y box i is weak for every weak equivalence y and cofibration i.

Let SymSeq(V) have Day convolution, let R be a commutative monoid in SymSeq(V), and require R_n to be cofibrant in V for **every n>=0, including n=0**. Section 9, Lemmas 9.1 and 9.3, applies these base hypotheses to R-modules in symmetric sequences. Its target is Mod_R^{s,+}, constructed from the positive level R-module model by the **symmetric monoidal** left Bousfield localization of Definition 3.1.6. The literal maps are ξ_n:F_n(QR_n)->R for all n>=0, with Q the base cofibrant replacement and F_n the ordinary degree-free functor whose right adjoint forgets the symmetric-group action. The localization retains their tensor saturation. The restriction n>0 belongs to the positive level generators; it does not remove ξ_0 from the localizing set. The name “stable” does not assert that ordinary suspension is a derived equivalence for arbitrary R (Remark 3.1.8).

Under (a) or (b), Alg_O(C) has the full transferred cofibrantly generated model structure with underlying weak equivalences and fibrations and free-I/free-J factorizations. Under the spectrum alternative, Theorem 4.1 gives the full transferred model on Alg_O(Mod_R), with weak equivalences and fibrations created in the W-colored stable-positive R-modules. Every small color set and all operadic profiles, including nullary profiles, are allowed. The base V and the target Mod_R are distinct categories, and the positive tensor unit need not be cofibrant.

The external-coefficient variant of published Remark 5.13 has its own hypotheses: the target model category D is a commutative C-algebra and is combinatorial or admissibly generated. For each finite family of **generating cofibrations** of D, positive multiplicities and arbitrary equivariant coefficient E in C, require the displayed weighted pushout products to lie in a class whose pushout and transfinite saturation consists of weak equivalences in D. This is the symmetric external-operad criterion. The nonsymmetric simplification instead tests E tensor j for generating **trivial** cofibrations j, when the target tensor is also a monoidal model tensor.

### Precisely restricted semi-model transfer

Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable.

Fix small generating cofibration and generating trivial-cofibration sets I and J, with trivial fibrations I-injective and fibrations J-injective.

Let W be a small set of colors and O a W-colored tensor operad, with symmetric actions, substitution, units and all finite profiles, including empty profiles. Alg_O(C) means algebras with operations O(c_1,...,c_n;c) tensor A(c_1) tensor ... tensor A(c_n) -> A(c); it does not mean algebras using categorical-product powers.

The underlying W-colored symmetric sequence of O is cofibrant in the projective profile/action model, including its nullary entries. Use the actual free/forgetful adjunction with bicomplete algebras and preservation by the forgetful functor of colimits over nonempty ordinals. The actual free-I domains are small relative to free-I cells; the actual free-J domains are small relative to free-J cell maps whose source has cofibrant underlying W-object. These are the ordinary free-cell relative-smallness conditions of the semi-model transfer.

For this transfer, the monoidal model condition is the pushout-product axiom of White–Yau Definition 2.1.1; Section 5.4 (p.30 in the readable author version) explicitly imposes no unit axiom. Theorem 6.3.1 does not require cofibrant domains of the chosen generating cofibrations I. Retain the stated semi-model convention and handle the empty color set separately.

Then Alg_O(C) is a cofibrantly generated semi-model category over C^W with underlying weak equivalences and fibrations. Cofibrant algebras are underlying cofibrant, and their cofibrations with cofibrant source are underlying cofibrations. The acyclic-cofibration/fibration factorization and corresponding lifting assertion carry the source-cofibrancy restrictions of a semi-model structure; they are not promoted to unrestricted full model axioms.

### Related source criteria

- See [Enriched and monoidal left Bousfield localization](left-bousfield-localization.md#source-specific-criteria).

## References

- L. G. Lewis, Jr., [*The stable category and generalized Thom spectra*, Appendix A](https://www.math.uchicago.edu/~may/MISC/GaunceApp.pdf), accepted Ph.D. thesis, University of Chicago, 1978: Propositions A.3.1–A.3.2, A.7.1(c), A.7.3, A.7.5 and A.9.3 and Lemma A.7.2, printed pages 153–155, 166–168 and 175–176.
- Mark Hovey, [*Model Categories*](https://doi.org/10.1090/surv/063), AMS, 1999, Proposition 2.4.2, printed pages 49–50, for compactness relative to closed T1 inclusion chains.
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Theorem 3.8: https://arxiv.org/pdf/1410.5675v4
- White–Yau, *Homotopical Adjoint Lifting Theorem*, Definitions 3.3.1–3.3.2 and Proposition 3.3.3: https://arxiv.org/pdf/1606.01803
- Schwede–Shipley, *Algebras and modules in monoidal model categories*, Proc. London Math. Soc. (3) 80 (2000), 491–511, Lemma 2.3 (pp.494–496) and Remark 2.4 (p.496): https://www.math.uni-bonn.de/people/schwede/AlgebrasModules.pdf
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, J. Topol. 11 (2018), 559–601, Section 2 (pp.563–564) and Theorem 5.11 with its smallness paragraph (p.573): https://jakobscholbach.github.io/reprints/Admissibility%20and%20rectification%20of%20colored%20symmetric%20operads.pdf
- Pavlov–Scholbach, *Homotopy theory of symmetric powers*, Section 7.5, Definition 7.5.1 and Proposition 7.5.4: https://arxiv.org/pdf/1510.04969
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, J. Inst. Math. Jussieu 18 (2019), 707–758, Section 9, Lemmas 9.1 and 9.3 (pp.754–755): https://jakobscholbach.github.io/reprints/Symmetric%20operads%20in%20abstract%20symmetric%20spectra.pdf
- Schwede–Shipley, *Algebras and modules in monoidal model categories*, Remark 2.4 (p.496), for the relative smallness requirement when global smallness is unavailable: https://doi.org/10.1112/S002461150001220X
- Schwede–Shipley, *Algebras and modules in monoidal model categories*, Lemma 6.2 and its tensor-cube proof (pp.506–510): https://www.math.uni-bonn.de/people/schwede/AlgebrasModules.pdf
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Proposition 5.7 and equation (5.9) (p.572), with nonempty profiles: https://jakobscholbach.github.io/reprints/Admissibility%20and%20rectification%20of%20colored%20symmetric%20operads.pdf
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Lemma 5.10 (pp.572–573) and proof of Theorem 5.11 (p.573): https://jakobscholbach.github.io/reprints/Admissibility%20and%20rectification%20of%20colored%20symmetric%20operads.pdf
- Pavlov–Scholbach, *Homotopy theory of symmetric powers*, Lemma 3.2.3: https://arxiv.org/pdf/1510.04969
- Pavlov–Scholbach, *Homotopy theory of symmetric powers*, Propositions 7.5.3–7.5.4: https://arxiv.org/pdf/1510.04969
- Schwede–Shipley, *Algebras and modules in monoidal model categories*, Definitions 3.1/3.3 (pp.496–497), Theorem 4.1(3) (pp.499–500), with scalar R the unit, and Lemma 2.3: https://www.math.uni-bonn.de/people/schwede/AlgebrasModules.pdf
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Theorem 5.11 (p.573) and Remark 5.13 (p.574): https://jakobscholbach.github.io/reprints/Admissibility%20and%20rectification%20of%20colored%20symmetric%20operads.pdf
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Section 2.1 (p.712), Definition 3.1.6 and Remark 3.1.8 (p.721), Theorem 3.2.1 (p.722), Theorem 4.1 (p.732), and Section 9 (pp.754–755): https://jakobscholbach.github.io/reprints/Symmetric%20operads%20in%20abstract%20symmetric%20spectra.pdf
- White–Yau, *Bousfield localization and algebras over colored operads*, Appl. Categ. Structures 26 (2018), 153–203, DOI 10.1007/s10485-017-9489-8. Readable author version arXiv:1503.06720v2, Theorem 6.3.1 (p.41), Definitions 2.1.1/2.2.1, Theorem 2.2.2 and Section 5.4: https://arxiv.org/pdf/1503.06720v2
- White–Yau, *Bousfield localization and algebras over colored operads*, Theorem 6.2.3 in the readable author version (p.38), for the distinct entrywise-cofibrant variant and its additional orbit condition: https://arxiv.org/pdf/1503.06720v2
