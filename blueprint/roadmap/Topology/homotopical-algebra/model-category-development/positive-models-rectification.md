# Positive models and rectification

Develop positive or positive flat stable structures for the supported symmetric spectra. State the level-zero cofibration rule and positive Omega-fibrant tests, and prove symmetric-power/orbit flatness and the replacement form of the unit axiom. The unit is not required to be positive cofibrant. Prove transfer to strict commutative objects and comparison with the chosen E-infinity operad only under the stated rectification hypotheses.

## Depends on

- [Stable models for general T-spectra](stable-spectrum-models.md)
- [Closed symmetric monoidal stable structure](stable-monoidal-structure.md)
- [Quillen presentation comparisons and coherence](presentation-comparisons.md)
- [Transfer to operadic algebras and modules](algebra-module-transfer.md)
- [A concrete E-infinity operad and algebra model](concrete-e-infinity.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **10.1** Provide positive or positive flat stable structures where they are needed for commutative algebra objects, together with comparison to the ordinary stable structure.

- **10.2** prove the appropriate transfer theorem for strict commutative algebras and the comparison with a concrete E-infinity operad under explicit rectification hypotheses.

- **10.3** Give a Quillen equivalence of algebra models where valid.

- **10.4** Document the distinction between operadic algebras and strict commutative objects throughout these comparisons.

- **10.5** Include the level-zero cofibration rule, positive Omega-fibrant tests, symmetric-power/orbit flatness, and the replacement form of the unit axiom.

- **10.6** The unit is not required to be positive cofibrant.

## Source-specific criteria

### Positive-spectrum source alternatives

Use either of the following sufficient base hypotheses. In the first case, Let C be a complete and cocomplete closed symmetric monoidal model category. Tensor product preserves the required small colimits separately in each variable. C is h-monoidal and flat, pretty small, and tractable. H-monoidality means that for every cofibration i and every object Y, Y tensor i is an h-cofibration (its cobase-change functor preserves weak equivalences); when i is trivial, all cobase changes of Y tensor i are weak equivalences. Pretty smallness means the existence of an auxiliary cofibrantly generated model on the same category with the same weak equivalences, a subset of the chosen cofibrations, and a generating cofibration set whose domains and codomains are compact (finitely presentable). Taking the auxiliary model to be the original model is a sufficient producer when its generating domains/codomains are compact. Flatness means that y box i is a weak equivalence for every weak equivalence y and every cofibration i; in particular, tensor with a cofibrant object preserves arbitrary weak equivalences. Tractability means local presentability and cofibrant generation, with the (trivial) cofibrations generated, under weak saturation, by maps with cofibrant sources. Quasitractability refers to the latter cofibrant-source condition alone. For each m>=0 choose a tractable model on Sigma_m-objects in C. Its weak equivalences are exactly underlying weak equivalences; its cofibrations contain projective cofibrations and are contained in underlying cofibrations. For p,q>=0, induction from Sigma_p times Sigma_q to Sigma_(p+q) of the pushout product of two chosen cofibrations is again a chosen cofibration.

In the second case, Alternatively let C be closed symmetric monoidal, h-monoidal and flat, cellular, cofibrantly generated, quasitractable and strongly admissibly generated. H-monoidality means that for every cofibration i and every object Y, Y tensor i is an h-cofibration (its cobase-change functor preserves weak equivalences); when i is trivial, all cobase changes of Y tensor i are weak equivalences. Flatness means that y box i is a weak equivalence for every weak equivalence y and every cofibration i; in particular, tensor with a cofibrant object preserves arbitrary weak equivalences. Use the projective models on finite-group objects, and require each underlying degree R_n to be cofibrant. Cellularity includes the specified relative-smallness/compactness inputs and effective-monomorphism condition. In pointed CGWH the source producer uses compact generating domains and actual closed inclusions, including the pointed smash/quotient closure; it does not assert local presentability, combinatoriality or pretty smallness. Admissible generation means that the domains and codomains of chosen generating cofibrations are small relative to cell(Y tensor_(product Sigma_(n_r)) box_r(x_r^(box n_r))) for all finite families of cofibrations x_r and all equivariant Y. Strong admissible generation means that these sources and targets are compact relative to those same cell classes.

### Positive level models

Let R be an actual commutative Day monoid in symmetric sequences over C; the intended choice is the specified S(T), for a cofibrant stabilizing object T. Work on its actual R-module spectrum carrier.

Use the positive-spectrum source alternatives stated in Positive models and rectification.

No assertion that ordinary suspension is a derived equivalence is contained in these hypotheses; ordinary stability needs the separate source criterion.

Use the actual free/evaluation generator families on R-modules, with positive generators restricted to degrees n>0.

Then the positive level model exists. Its positive cofibrations are the corresponding ordinary cofibrations whose degree-zero component is an isomorphism. Positive level weak equivalences and fibrations are tested at n>0; their degree-zero components are unrestricted. The complete free-positive generator small-object arguments supply the actual factors.

### Positive stable models and positive Omega tests

Let R be an actual commutative Day monoid in symmetric sequences over C; the intended choice is the specified S(T), for a cofibrant stabilizing object T. Work on its actual R-module spectrum carrier.

Use the positive-spectrum source alternatives stated in Positive models and rectification.

No assertion that ordinary suspension is a derived equivalence is contained in these hypotheses; ordinary stability needs the separate source criterion.

Localize the positive level model at the actual derived stabilization/free-spectrum maps specified by the source, including the source generator domains and codomains.

Then the positive stable model exists with unchanged positive cofibrations. Fibrant objects are positively level-fibrant and local for the actual derived internal-Hom stabilization tests. In the free sphere S(T) specialization, the derived adjoint bonding maps give the appropriate positive T-Omega test at n>0, with no extra degree-zero fibrancy requirement. In the native S1 spectrum models these are the actual positive Omega spectra. Ordinary suspension stability requires its separate criterion.

### Ordinary/positive stable comparison and replacement units

Let R be an actual commutative Day monoid in symmetric sequences over C; the intended choice is the specified S(T), for a cofibrant stabilizing object T. Work on its actual R-module spectrum carrier.

Use the positive-spectrum source alternatives stated in Positive models and rectification.

No assertion that ordinary suspension is a derived equivalence is contained in these hypotheses; ordinary stability needs the separate source criterion.

Use the positive and ordinary stable R-module models on the same actual tensor category. Let X be positively cofibrant, and q:Q-positive(R)->R the actual positive cofibrant replacement of the tensor unit.

Then stable weak equivalences in the positive and ordinary models coincide, and the identity gives a Quillen equivalence with the actual monoidal unit comparison. The maps q tensor_R X and X tensor_R q are stable weak equivalences, supplying the replacement form of the unit axiom. If the degree-zero tensor unit is noninitial, R is not positively cofibrant because the initial-to-R degree-zero map is not an isomorphism.

### Finite-group symmetric flatness

Let R be an actual commutative Day monoid in symmetric sequences over C; the intended choice is the specified S(T), for a cofibrant stabilizing object T. Work on its actual R-module spectrum carrier.

Use the positive-spectrum source alternatives stated in Positive models and rectification.

No assertion that ordinary suspension is a derived equivalence is contained in these hypotheses; ordinary stability needs the separate source criterion.

Use the actual positive stable cofibration class on R-modules, and every finite multi-index family of its cofibrations/trivial cofibrations.

Then for every equivariant weak equivalence y and finite positive-cofibration family v, y box_(product Sigma_(n_r)) box_r(v_r^(box n_r)) is a stable weak equivalence. For arbitrary equivariant Y, Y tensor_(product Sigma_(n_r)) box_r(v_r^(box n_r)) is an h-cofibration, acyclic when the v_r are trivial. These full orbit/pushout-product statements supply operadic acyclic-cell closure and symmetric flatness; ordinary flatness and the monoid axiom hold as well.

### Strong admissibility and ordinary underlying cofibrancy

Let R be an actual commutative Day monoid in symmetric sequences over C; the intended choice is the specified S(T), for a cofibrant stabilizing object T. Work on its actual R-module spectrum carrier.

Use the positive-spectrum source alternatives stated in Positive models and rectification.

No assertion that ordinary suspension is a derived equivalence is contained in these hypotheses; ordinary stability needs the separate source criterion.

Let W be a small set of colors and O a W-colored tensor operad, with symmetric actions, substitution, units and all finite profiles, including empty profiles. Alg_O(C) means algebras with operations O(c_1,...,c_n;c) tensor A(c_1) tensor ... tensor A(c_n) -> A(c); it does not mean algebras using categorical-product powers.

Fix classes Y_n of equivariant sequence arrows for every finite multiplicity tuple. For each y in Y_n require y box (-) to preserve the chosen underlying (trivial) cofibrations. Require that induction of y_u box box_i h_i^(box n_i) from Sigma_u times (product Sigma_(n_i) semidirect product product Sigma_(t_i)^(n_i)) to Sigma_(u+sum n_i t_i) be a chosen (trivial) cofibration for all finite families of generating (trivial) h_i in degrees t_i>0. This is the full stronger positive finite-action condition.

Require each actual profile component of the operadic unit map eta_O to be in the weak saturation cof(R tensor Y_n), including the empty and unary profiles.

Then forgetting a positively cofibrant O-algebra produces an ordinary, nonpositive cofibrant R-module; similarly, its cofibrations with cofibrant source become ordinary cofibrations. The conclusion is not positive underlying cofibrancy. The canonical stronger positive model construction provides a producer in the combinatorial case; its identification with a named classical positive-flat model requires a separate cofibration-class comparison.

### Strict commutative rectification

Let R be an actual commutative Day monoid in symmetric sequences over C; the intended choice is the specified S(T), for a cofibrant stabilizing object T. Work on its actual R-module spectrum carrier.

Use the positive-spectrum source alternatives stated in Positive models and rectification.

No assertion that ordinary suspension is a derived equivalence is contained in these hypotheses; ordinary stability needs the separate source criterion.

Let E be the actual enriched Barratt–Eccles operad, with its all-arity augmentation E->Comm a stable weak equivalence, including arity zero. Comm has the tensor unit in every arity with trivial actions and the actual commutative operadic composition.

Then strict Comm-algebras have the full positive stable algebra model. Every actual map of operads with these created algebra models gives the change-of-operad extension/restriction Quillen adjunction. Along E->Comm it is a Quillen equivalence between the concrete E-infinity algebra model and the strict commutative algebra model. More generally, a map of admissible colored operads whose components satisfy the full symmetric-flat pushout-product condition gives a Quillen equivalence under the source tractability and filtered-colimit/strong-admissible-generation conditions. Aritywise contractibility alone is not the rectification hypothesis.

### Related source criteria

- See [stable monoidal structure](stable-monoidal-structure.md#source-specific-criteria).

## References

- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Definition 2.3.3, Notation 2.3.5 and Definitions 3.1.3–3.1.5: https://arxiv.org/pdf/1410.5699
- Mandell–May–Schwede–Shipley, *Model categories of diagram spectra*, Theorem 14.1: https://www.math.uchicago.edu/~may/PAPERS/mmssLMSDec30.pdf
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Definition 3.1.6 and Theorem 3.2.1: https://arxiv.org/pdf/1410.5699
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Appendix Lemma 9.1: https://arxiv.org/pdf/1410.5699
- Mandell–May–Schwede–Shipley, *Model categories of diagram spectra*, Theorem 14.2: https://www.math.uchicago.edu/~may/PAPERS/mmssLMSDec30.pdf
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Proposition 3.3.1: https://arxiv.org/pdf/1410.5699
- Schwede–Shipley, *Equivalences of monoidal model categories*, Theorem 7.2 proof, positive unit argument: https://arxiv.org/pdf/math/0209342
- Mandell–May–Schwede–Shipley, *Model categories of diagram spectra*, Theorems 14.1–14.2: https://www.math.uchicago.edu/~may/PAPERS/mmssLMSDec30.pdf
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Proposition 3.5.1 and equations (3.5.2)–(3.5.3): https://arxiv.org/pdf/1410.5699
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Proposition 3.4.2 and Appendix Lemma 9.3: https://arxiv.org/pdf/1410.5699
- Pavlov–Scholbach, *Homotopy theory of symmetric powers*, Theorem 4.3.7 and Propositions 7.5.3–7.5.4: https://arxiv.org/pdf/1510.04969
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Definition 2.3.3(5), Proposition 2.3.10 and Theorem 4.4: https://arxiv.org/pdf/1410.5699
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Theorems 4.1 and 4.6, Example 4.7: https://arxiv.org/pdf/1410.5699
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Theorem 7.5, corrected v4 statement: https://arxiv.org/pdf/1410.5675v4
