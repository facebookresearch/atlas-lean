# A concrete E-infinity operad and algebra model

Construct a specific E-infinity operad, such as Barratt-Eccles, in the selected enrichment. Include all arities, arity zero, units, substitution and symmetric actions. Prove contractibility of arities and freeness of the relevant symmetric-group actions, then connect those statements to projective cofibrancy, admissibility and the algebra model under the source hypotheses. A contractible collection alone is not an operad or a transfer theorem.

## Depends on

- [Transfer to operadic algebras and modules](algebra-module-transfer.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **8.1** Integrate a specific operad with contractible arities and free symmetric-group actions into the selected enrichment, then construct its algebra model structure under the appropriate admissibility hypotheses.

- **8.2** Existing Barratt–Eccles constructions are a candidate entry point.

- **8.3** all arities, including arity zero, substitution, symmetric actions, units, and operadic algebra axioms are represented.

- **8.4** Connect aritywise freeness/contractibility to the relevant cofibrancy and transfer results.

- **8.5** Include change-of-operad adjunctions and their homotopical behavior.

## Source-specific criteria

### The full Barratt–Eccles operad

Work in simplicial sets with Cartesian product and the specified finite-set associative operad of linear orders. Use the codiscrete nerve functor W, whose q-simplices on a set X are tuples {0,…,q}→X.

Then the specified Barratt–Eccles operad is W(Assoc). Its arity-n q-simplices are tuples of permutations (Sigma_n)^(q+1), its faces/degeneracies omit/repeat coordinates, its left actions are diagonal, and substitution is coordinatewise permutation substitution. Its unit and all finite arities are part of the actual operad, including BE(0)=point. Retain the specified ambient universe of the operad.

### Projective symmetric-group cofibrancy and contraction

For each finite n, use the usual projective model on simplicial Sigma_n-objects, with underlying Kan–Quillen weak equivalences/fibrations and free Sigma_n-boundary generators. Use the actual all-degree freeness and explicit extra-degeneracy contraction of BE(n).

Then BE(n) is projectively cofibrant and the actual augmentation BE(n)->point is a weak equivalence for every n>=0. This is the Sigma-cofibrant E-infinity criterion in the simplicial enrichment, with no omission of the nullary component.

### Monoidal transport of the operad

Let H:sSet->C be a specified strong symmetric monoidal transport from Cartesian simplicial sets to the chosen tensor enrichment, preserving the required colimits and equivariant structures. For its homotopical assertion require its equivariant prolongations to be left Quillen in the ordinary action models. A concrete pointed-topological case is geometric realization followed by adjoining a disjoint basepoint.

For an internal spectrum operad, compose with the actual strong symmetric monoidal free-at-zero functor into the ordinary R-module spectrum model. Use cofibrant source unit/enrichment hypotheses that make this ordinary transport left Quillen; no left-Quillen assertion is made for the positive target unit.

Then H(BE), and its specified free-spectrum image when used, are actual all-arity tensor operads with transported symmetric actions/substitution/unit and augmentation to the commutative operad. The aritywise augmentation is a weak equivalence in the ordinary model under those homotopical transport hypotheses. The algebra action uses tensor powers, not categorical-product powers.

### Positive stable Barratt–Eccles algebra models

Let R be an actual commutative Day monoid in symmetric sequences over C; the intended choice is the specified S(T), for a cofibrant stabilizing object T. Work on its actual R-module spectrum carrier.

Use the positive-spectrum source alternatives stated in Positive models and rectification.

No assertion that ordinary suspension is a derived equivalence is contained in these hypotheses; ordinary stability needs the separate source criterion.

Let O be the actual internal or external-enriched Barratt–Eccles operad just transported, with its full tensor operadic algebra category.

Then O-algebras have the full transferred positive stable model structure with weak equivalences and fibrations created in the chosen positive stable spectrum model. Ordinary-versus-positive equality of stable weak equivalences transports its aritywise augmentation comparison to this model when that comparison is used.

### Related source criteria

- See [positive models rectification](positive-models-rectification.md#source-specific-criteria).

## References

- Berger–Fresse, *Combinatorial operad actions on cochains*, Section 1.1.5, classical simplicial Barratt–Eccles operad: https://arxiv.org/pdf/math/0109158
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Section 9.1, explicit Barratt–Eccles construction: https://arxiv.org/pdf/1410.5675v4
- Berger–Fresse, *Combinatorial operad actions on cochains*, Section 1.1.5: https://arxiv.org/pdf/math/0109158
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Section 9.1: https://arxiv.org/pdf/1410.5675v4
- Spitzweck, *Operads, Algebras and Modules in General Model Categories*, Theorem 5, applicability to Sigma-cofibrant operads: https://arxiv.org/pdf/math/0101102
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Theorem 3.8 and Remark 5.13: https://arxiv.org/pdf/1410.5675v4
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Theorem 4.9: https://arxiv.org/pdf/1410.5699
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Theorem 4.1, Example 4.7 and Theorem 4.9: https://arxiv.org/pdf/1410.5699
- Pavlov–Scholbach, *Admissibility and rectification of colored symmetric operads*, Remark 5.13: https://arxiv.org/pdf/1410.5675v4
