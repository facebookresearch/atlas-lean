# Structured algebra under monoidal Quillen comparison

Lift a suitable weak monoidal Quillen adjunction to tensor operadic algebra and module categories. Specify the actual operad transport and admissibility assumptions and prove the lifted adjunction and equivalence from their source cell comparisons. Retain operadic coherence and compare underlying derived functors. Transport of strict commutative objects carries additional hypotheses rather than being inferred from general operadic transfer.

## Depends on

- [Quillen presentation comparisons and coherence](presentation-comparisons.md)
- [Transfer to operadic algebras and modules](algebra-module-transfer.md)
- [A concrete E-infinity operad and algebra model](concrete-e-infinity.md)
- [Replacement preserving algebraic structure](structured-replacements.md)
- [Positive models and rectification](positive-models-rectification.md)
- [Relative tensor, Hom and change of scalars](relative-modules-scalars.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **12.1** Lift suitable monoidal Quillen adjunctions to operadic algebra and module categories.

- **12.2** specify operad transport and admissibility hypotheses, prove the lifted Quillen adjunction/equivalence, and compare underlying derived functors.

- **12.3** Retain the operadic coherence needed for structured algebra; include the additional hypotheses for strict commutative algebra transport.

## Source-specific criteria

### The actual lifted operadic adjunction

Let C,D be locally presentable closed symmetric monoidal categories with tensor preserving colimits, F:C<->D:G an adjunction, and G symmetric lax monoidal. Let W be small, O an operad in C and P an operad in D, with an actual map O->G(P).

The tensor operadic algebra models exist on both sides with created weak equivalences/fibrations, and F<->G is Quillen. For the forward transported-operad version use the operad left adjoint F-Operad to the objectwise lax functor G; if F is merely weak monoidal it is not asserted to preserve operads objectwise.

Then G with restriction along O->G(P) is the right adjoint of an actual lifted algebra functor F-Algebra, and the lifted pair is Quillen. Its underlying right functor is the actual G followed by the original action restriction, with full operadic coherence.

### Weak monoidal operadic Quillen equivalence

Let F:C <-> D:G be a Quillen adjunction with G symmetric lax monoidal. Require the induced oplax maps F(X tensor Y)->F(X) tensor F(Y) to be weak equivalences for cofibrant X,Y, and F(Q1_C)->1_D to be a weak equivalence for a cofibrant replacement Q1_C->1_C. If an equivalence is asserted, also assume the underlying Quillen adjunction is a Quillen equivalence.

Both C,D are tractable closed symmetric monoidal model categories. Tractability means local presentability and cofibrant generation, with the (trivial) cofibrations generated, under weak saturation, by maps with cofibrant sources. Quasitractability refers to the latter cofibrant-source condition alone. Assume weak equivalences are stable under filtered colimits, or the source C is strongly admissibly generated. Admissible generation means that the domains and codomains of chosen generating cofibrations are small relative to cell(Y tensor_(product Sigma_(n_r)) box_r(x_r^(box n_r))) for all finite families of cofibrations x_r and all equivariant Y. Strong admissible generation means that these sources and targets are compact relative to those same cell classes.

Each of C,D is either left proper or has cofibrant tensor unit. The transferred profilewise models on the W-colored operads themselves exist, and O is cofibrant as an operad in that actual model. The two relevant algebra models are transferred full models; these operad/model existence inputs have the conventional symmetric-cell producer above.

Then the lifted pair Alg_O(C)<->Alg_(F-Operad O)(D) is a Quillen equivalence. The natural underlying comparison F(Q(U A))->U(F-Algebra A) is a weak equivalence for cofibrant structured A, so it compares the underlying derived functors. A distinct Sigma-cofibrant variant gives semi-model equivalence when both O,P are projectively Sigma-cofibrant, the adjoint O->G(P) has entrywise weak-equivalence mate F(O)->P, and generating cofibrations in C have cofibrant domains.

### Weak monoidal module comparison

Let F:C <-> D:G be a Quillen adjunction with G symmetric lax monoidal. Require the induced oplax maps F(X tensor Y)->F(X) tensor F(Y) to be weak equivalences for cofibrant X,Y, and F(Q1_C)->1_D to be a weak equivalence for a cofibrant replacement Q1_C->1_C. If an equivalence is asserted, also assume the underlying Quillen adjunction is a Quillen equivalence.

The tensor units of C and D are cofibrant. Let A be a cofibrant associative monoid in C, and suppose the forgetful functors create full models on modules over A and over its actual transported monoid F-Monoid(A).

For the fibrant-target version, additionally require weak scalar invariance in both bases and a fibrant target monoid; retain the actual source/target module model hypotheses.

Then the lifted adjunction of the specified module categories is a Quillen equivalence, and its natural underlying comparison F(U M)->U(F-Module M) is weak for cofibrant M. Its derived comparison respects scalar extension and identity/composition. The theorem with cofibrant units is not applied unchanged to a noncofibrant positive unit.

### Strict commutative transport through rectification

Use source/target symmetric monoidal Quillen adjunctions and the full strict-commutative/E-infinity algebra models. In the strong symmetric monoidal route require the underlying adjunction to be a Quillen equivalence, the source operadic unit collection map to be a projective cofibration, plus the tractability, filtered-colimit/strong-generation and properness-or-cofibrant-unit hypotheses of the lifted algebra theorem.

For a merely weak monoidal Quillen equivalence, use a cofibrant E-infinity operad for transport. Require the actual transported augmentation to the target Comm operad to be an aritywise weak equivalence, and require the full symmetric-flat pushout-product criterion for rectification in both bases: every operad-component weak equivalence y box_(product Sigma_(n_r)) box_r i_r^(box n_r) is weak for every finite family of cofibrations i_r.

Then transport followed by the established E-infinity-to-Comm comparisons gives a Quillen equivalence of strict commutative algebra models, with the specified underlying derived functor comparisons. A strong symmetric monoidal F uses its actual objectwise Comm transport; a weak F uses the actual operad left adjoint and rectification, preserving the distinction between operadic and strict commutative structures.

### Related source criteria

- See [presentation comparisons](presentation-comparisons.md#source-specific-criteria).

## References

- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Theorem 8.10 and its right-action formula: https://arxiv.org/pdf/1410.5675v4
- White–Yau, *Homotopical Adjoint Lifting Theorem*, Definitions 3.3.4–3.3.6: https://arxiv.org/pdf/1606.01803
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Theorem 8.10 and formulas (8.11)–(8.16): https://arxiv.org/pdf/1410.5675v4
- White–Yau, *Homotopical Adjoint Lifting Theorem*, Theorem 4.3.2: https://arxiv.org/pdf/1606.01803
- Schwede–Shipley, *Equivalences of monoidal model categories*, Theorem 3.12 and Proposition 5.1: https://arxiv.org/pdf/math/0209342
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Corollary 8.18 and Theorem 8.10: https://arxiv.org/pdf/1410.5675v4
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Theorems 4.6 and 4.13: https://arxiv.org/pdf/1410.5699
