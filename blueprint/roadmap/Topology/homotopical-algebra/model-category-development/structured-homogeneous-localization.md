# Localization of structured algebra at homotopy classes

Develop structured localization both for coherent central classes β : U → A with U tensor-invertible, and for homogeneous multiplicative families in E1 ring spectra satisfying the graded left Ore conditions. Prove the derived mapping-space universal properties, telescope or relative-tensor descriptions under their hypotheses, functoriality and base-change comparisons. Retain E-infinity structure in the applicable commutative case.

## Depends on

- [Derived mapping objects and stable invariants](derived-mappings.md)
- [A concrete E-infinity operad and algebra model](concrete-e-infinity.md)
- [Replacement preserving algebraic structure](structured-replacements.md)
- [Relative tensor, Hom and change of scalars](relative-modules-scalars.md)
- [Structured algebra under monoidal Quillen comparison](structured-quillen-transport.md)
- [Enriched and monoidal left Bousfield localization](left-bousfield-localization.md)
- [Localization and stabilization comparison](localization-stabilization.md)
- [Coherent change of indexing and base](indexed-base-change.md)
- [Iterated stabilization and independent shifts](iterated-stabilization.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **18.1** Construct derived localization of suitable algebra objects at specified central or homotopically commutative classes, including classes in shifted degrees when the enrichment supports them.

- **18.2** An abstract homogeneous class can be presented as `β : U ⟶ A` for a tensor-invertible object `U`.

- **18.3** prove the universal property through derived mapping spaces of structured algebras.

- **18.4** Give a telescope or relative-tensor description of the underlying module where justified, prove functoriality, and retain E-infinity structure in the applicable commutative case.

- **18.5** Include compatibility with appropriate monoidal localizations and base change.

## Source-specific criteria

### Coherent homogeneous central actions

Let C-infinity be the derived presentable closed symmetric monoidal category of the chosen model. Let U be an object with a specified tensor inverse, evaluation/coevaluation equivalences and their coherence. Let A be an algebra and beta:U->A an actual derived class.

One sufficient centrality producer is E-infinity/commutative A. A second is an associative A over an explicitly given E-infinity/commutative coefficient algebra R, with beta factoring U->R->A. More general associative centrality must be supplied as coherent bimodule/center action data with the full tensor interchanges; a commutation equation only in pi_*(A) is not such data.

Then there is the canonical coherent beta multiplication action U tensor M->M on the relevant modules, produced by the commutative coefficient structure in the stated sufficient cases. A structured map f:A->B is beta-inverting precisely when U tensor B->B induced by f(beta) is an equivalence. This definition supports shifted homogeneous classes by taking U to be an appropriate invertible suspension object.

### Generator-indexed telescope reflection

Let C-infinity be presentable and stable with ordinary suspension an equivalence; its derived symmetric tensor preserves small colimits separately. Let R be an E-infinity algebra, U tensor-invertible, and beta_R:U->R a class. Let M be an R-module, and use the coherent central coefficient action. For E-infinity A and beta:U->A take R=A.

Fix a small family G of generators detecting equivalences by all shifted derived mapping spaces. Use the small localizing map family (R tensor U^(j+1) tensor Sigma^k G)->(R tensor U^j tensor Sigma^k G), induced by beta_R, for j,k in the integers and G in that family. No hypothesis that the unit alone generates is made.

Then the homotopy telescope M -> U^-1 tensor M -> U^-2 tensor M -> ... is beta-local, and its unit induces an equivalence Map_R(Telescope_beta M,N)->Map_R(M,N) for every beta-local N. It is the actual derived localization at the specified map family. Naturally Telescope_beta(M) is equivalent to Telescope_beta(R) tensor_R-derived M, and the construction is functorial on the original module maps.

### Structured algebra localization and mapping spaces

Use the presentable stable tensor/coefficient hypotheses and explicit beta generator family of the module telescope theorem. Let A be an E1 or E-infinity algebra over an explicitly commutative coefficient R, with beta induced from U->R; in the direct commutative case let R=A and beta:U->A. The selected strict or operadic model presentations have the actual admissibility/rectification bridges needed to compute their structured derived mapping spaces.

The module localizing family is the explicit small beta family already stated. Presentability supplies accessible localization. For a concrete model presentation the specified left-proper cellular or combinatorial existence hypotheses and the algebra transfer/rectification conditions are retained. Tensor closure and structured localization are conclusions to be obtained from the telescope reflection.

Then the localized underlying module acquires the relevant E1/E-infinity algebra structure and an actual structured unit A->A[beta^-1]. Precomposition identifies the structured derived mapping space from A[beta^-1] to B with the full subspace of maps A->B whose beta action U tensor B->B is an equivalence. In the commutative case E-infinity structure is retained; the ordinary spectrum specialization recovers the commutative cell-algebra localization. The module telescope/relative-tensor comparison is the underlying-module comparison of this structured construction.

### Homogeneous localization under derived base change

Use the structured localization theorem with the presentable stable tensor/coefficient hypotheses. Let F be a derived colimit-preserving symmetric monoidal functor, with a specified equivalence F(U)->U-prime and the actual transported beta class. For coefficient or algebra base change use the actual derived relative extension along the given algebra map.

For strict model representatives use the established admissible monoidal Quillen lift/rectification and the necessary flat/cofibrant replacements; the derived statement is not replaced by an underived tensor formula without those conditions.

Then the canonical structured comparison F(A[beta^-1])->F(A)[F(beta)^-1] is an equivalence. In particular, derived coefficient/algebra extension commutes with beta localization, and the module relative-tensor comparisons agree. The original identity/composition, local replacement and unit maps give coherent natural comparisons.

### Graded Ore localization

Let A be an E1 ring spectrum in ordinary spectra. Let S be a set of homogeneous elements of pi_*(A) containing 1 and closed under multiplication. For every homogeneous x in pi_*(A) and every s in S, require a homogeneous y in pi_*(A) and a t in S with t*x=y*s. For every homogeneous x in pi_*(A) and every s in S with x*s=0, require a t in S with t*x=0. These are the graded left Ore conditions; homotopically central or graded-commutative coefficients give conventional specializations.

Use ordinary suspension-indexed homotopy groups, not naive symmetric-spectrum groups without their separate detection/semistability hypotheses.

Then there is an E1 ring A[S^-1] with its actual algebra unit. For every E1 ring B, precomposition Map_Alg(A[S^-1],B)->Map_Alg(A,B) identifies a full subspace whose maps send each s in S to an invertible homogeneous element of pi_*(B). Its underlying module theory is the actual S-local module reflection, with homotopy groups the graded localization under the Ore condition.

### Related source criteria

- See [left bousfield localization](left-bousfield-localization.md#source-specific-criteria).

## References

- Elmendorf–Kriz–Mandell–May, *Rings, Modules, and Algebras in Stable Homotopy Theory*, Chapter V, Section 1, homogeneous coefficient actions: https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/EKMM.pdf
- Lurie, *Higher Algebra*, September 18, 2017, Section 7.2.3, Definition 7.2.3.1 and Remarks 7.2.3.2/7.2.3.7, PDF pages 1248/1250. [Manuscript](https://www.math.ias.edu/~lurie/papers/HA.pdf).
- Elmendorf–Kriz–Mandell–May, *Rings, Modules, and Algebras in Stable Homotopy Theory*, Chapter V, Definition 1.12, Lemmas 1.13 and 1.15: https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/EKMM.pdf
- Elmendorf–Kriz–Mandell–May, *Rings, Modules, and Algebras in Stable Homotopy Theory*, Chapter VIII, Proposition 4.1: https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/EKMM.pdf
- Lurie, *Higher Algebra*, September 18, 2017, Proposition 7.2.3.17, Remark 7.2.3.18, Construction 7.2.3.19 and Proposition 7.2.3.20, PDF pages 1254–1255. [Manuscript](https://www.math.ias.edu/~lurie/papers/HA.pdf).
- Lurie, *Higher Algebra*, September 18, 2017, Definition 2.2.1.6, Example 2.2.1.7 and Proposition 2.2.1.9, PDF pages 196–197. [Manuscript](https://www.math.ias.edu/~lurie/papers/HA.pdf).
- Elmendorf–Kriz–Mandell–May, *Rings, Modules, and Algebras in Stable Homotopy Theory*, Chapter VIII, Theorems 2.1–2.2 and Proposition 4.1/Theorem 4.2: https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/EKMM.pdf
- Pavlov–Scholbach, *Symmetric operads in abstract symmetric spectra*, Theorem 4.9 for the operadic/infinity algebra bridge: https://arxiv.org/pdf/1410.5699
- Lurie, *Higher Algebra*, September 18, 2017, Proposition 2.2.1.9, PDF page 197. [Manuscript](https://www.math.ias.edu/~lurie/papers/HA.pdf).
- Elmendorf–Kriz–Mandell–May, *Rings, Modules, and Algebras in Stable Homotopy Theory*, Chapter V, Lemma 1.15 and its iterated-localization argument: https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/EKMM.pdf
- Lurie, *Higher Algebra*, September 18, 2017, Definition 7.2.3.1, Remark 7.2.3.7, Propositions 7.2.3.17/7.2.3.20 and Proposition 7.2.3.27, PDF pages 1248/1250/1254–1255/1259. [Manuscript](https://www.math.ias.edu/~lurie/papers/HA.pdf).
