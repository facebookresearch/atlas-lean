# Serre automorphisms, categorical actions and fixed points

For a symmetric monoidal bicategory, construct the Serre automorphism on its fully dualizable core from evaluation, the right adjoint of evaluation, unitors and symmetry. Prove its pseudonaturality and monoidality using the complete duality/adjunction comparisons. These give a coherent SO(2)-action and its categorical homotopy fixed points.

The all-dimensional O(n)-action and tangential classification below are conditional consequences of the framed and tangential Cobordism Hypotheses for the stated target and tangential structure. Lurie’s chapter states these hypotheses and gives a proof sketch; the two-dimensional Serre action and categorical fixed-point calculation have separate published proofs. For a symmetric monoidal semantic comparison of complete n-fold presentations, transport the height-two construction with its comparison maps and coherent choices, and retain the all-dimensional hypotheses separately.

## Depends on

- [Minimal Γ-operations for object duality](gamma-object-duality.md)
- [Actual adjunctions and walking-adjunction comparisons](adjunction-walking-comparison.md)
- [Recursive full dualizability on actual cells](recursive-full-dualizability.md)
- [Strong symmetric monoidal functors of complete Segal models](gamma-strong-functors.md)
- [Higher symmetric monoidal transformations with fixed boundaries](gamma-higher-transformations.md)
- [Model comparisons preserving higher categorical semantics](semantic-presentation-comparisons.md)
- [Tricategories and the boundary of strictification](../tricategories-gray-boundary.md)

## Expansion

1. The two-dimensional Serre composite, its inverse and its evaluation/adjunction/symmetry factors.
2. Pseudonaturality, monoidality, choice comparisons and preservation through structured functor comparisons.
3. The complete SO(2)-action and its trifunctor coherence.
4. The bicategory Nat(Δ,ρ) of homotopy fixed points, including tritransformations, modifications and perturbations.
5. The Serre-trivialization comparison and the framed two-dimensional evaluation comparison.
6. The separately stated all-dimensional O(n) and tangential comparisons, conditional on the corresponding Cobordism Hypotheses.

## Categorical SO(2) action and fixed points

The Serre automorphism is a monoidal pseudonatural equivalence of the identity on the fully dualizable core. Hesse–Valentino's construction gives the SO(2)-action ρₛ. For the full action trifunctor ρ:BΠ₂(SO(2))→Bicat and the constant trifunctor Δ at the terminal bicategory, construct Nat(Δ,ρ) with all transformation, modification and perturbation coherence.

For the Serre action, this bicategory is equivalent to the bicategory of fully dualizable objects with a 2-isomorphism Sₓ⇒idₓ, compatible equivalences and 2-isomorphisms. Hesse–Valentino’s Proposition 5.8 and Corollary 5.9 compare this action with evaluation on the freely presented coherent fully dualizable object. The identification of that presentation with framed bordisms is a separate framed two-dimensional Cobordism Hypothesis comparison. Corollary 5.9 proves a bicategorical evaluation equivalence; Remark 5.10 leaves its monoidal strengthening to a separate coherence argument. The oriented-bordism comparison additionally needs the homotopy-orbit identification discussed in §7.

## Higher-dimensional and tangential scope

Assume the framed Cobordism Hypothesis for the symmetric monoidal (∞,n)-category with duals under consideration, or for the fully dualizable part of a general target. Under this hypothesis, Corollary 2.4.10 gives an O(n)-action on its maximal groupoidal core. Also assume the corresponding tangential Cobordism Hypothesis. For a continuous homomorphism χ:G→O(n), with the CW hypotheses on G and EG used in Remark 2.4.24, Theorem 2.4.26 then identifies symmetric monoidal field theories on G-manifolds with genuine homotopy fixed points of the restricted action. The more general (X,ζ)-version uses a CW complex X, a rank-n inner-product vector bundle ζ, and its principal O(n)-frame bundle, exactly as in Theorem 2.4.18. These conditional comparisons retain every finite dimension n and every stated tangential case.

These conditional higher comparisons concern the groupoidal core. They do not assert an O(n)-action on the entire non-groupoidal target, nor derive all tangential classification from the bicategorical Serre computation alone.

## References

- Jan Hesse and Alessandro Valentino, [*The Serre automorphism via homotopy actions and the cobordism hypothesis for oriented manifolds*](https://cahierstgdc.com/wp-content/uploads/2019/04/Hesse_Valentino-LX-2.pdf), *Cahiers de Topologie et Géométrie Différentielle Catégoriques* 60 (2019), 194–236. Definition 2.4, Proposition 2.8 (p. 202) and Proposition 2.12 (p. 206) construct the Serre map and its pseudonaturality and monoidality. Definition 4.1, Example 4.2 and Theorem 4.3 (pp. 211–215) give the SO(2)-action and its categorical fixed points. Proposition 5.8 and Corollary 5.9 (pp. 226–227) give the evaluation comparison for the free coherent fully dualizable presentation. Remark 5.10 (p. 228) distinguishes the monoidal strengthening, and §7 (pp. 231–233) treats the additional homotopy-orbit/bordism comparison.
- Jan Hesse, Christoph Schweigert and Alessandro Valentino, [*Frobenius algebras and homotopy fixed points of group actions on bicategories*](https://ftp.gwdg.de/pub/misc/EMIS/journals/TAC/volumes/32/18/32-18.pdf), *Theory and Applications of Categories* 32 (2017), 652–681. Definitions 3.7 and 3.10 and Remarks 3.13–3.16 (pp. 661–670) describe full action and Nat(Δ,ρ) data. Theorem 4.1 (p. 671) computes the trivial SO(2)-action; Theorem 4.3 of Hesse–Valentino above treats a monoidal pseudonatural automorphism.
- Piotr Pstrągowski, [*On dualizable objects in monoidal bicategories*](https://tac.mta.ca/tac/volumes/38/9/38-09.pdf), *Theory and Applications of Categories* 38 (2022), 257–310. Theorems 3.16 (p. 275) and 4.27 (p. 291) prove the coherence/evaluation equivalences for coherent dual and fully dual pairs. Remark 4.28 (p. 291) separates this free presentation from the additional framed-bordism comparison.
- Jacob Lurie, [*On the Classification of Topological Field Theories*](https://www.intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf), *Current Developments in Mathematics* 2008, 129–280, [DOI:10.4310/CDM.2008.v2008.n1.a3](https://doi.org/10.4310/CDM.2008.v2008.n1.a3). Theorem 2.4.6 (p. 187), Corollary 2.4.10 (p. 188), Warning 2.4.13 and Example 2.4.14 (p. 189), Theorems 2.4.18 and 2.4.26 (pp. 190–192), and Remark 2.4.24 (p. 191) state the framed, O(n), tangential and homotopy-fixed-point comparisons. The introduction to §3 (p. 198) describes the argument as a sketch. These all-dimensional comparisons are conditional on the stated Cobordism Hypotheses here; their sketch is not used as a settling proof.
