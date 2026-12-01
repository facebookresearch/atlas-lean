# Serre automorphisms, categorical actions and fixed points

For a symmetric monoidal bicategory, construct the Serre automorphism on its fully dualizable core from evaluation, the right adjoint of evaluation, unitors and symmetry. Prove its pseudonaturality and monoidality using the complete duality/adjunction comparisons. These give a coherent SO(2)-action and its categorical homotopy fixed points.

Keep this two-dimensional construction separate from the all-dimensional O(n)-action and tangential classification supplied by the Cobordism Hypothesis. For a complete n-fold presentation, use the established symmetric monoidal semantic comparison to interpret the construction on its higher target; transport retains the actual comparison maps and coherent choices.

## Depends on

- [Minimal Γ-operations for object duality](gamma-object-duality.md)
- [Actual adjunctions and walking-adjunction comparisons](adjunction-walking-comparison.md)
- [Recursive full dualizability on actual cells](recursive-full-dualizability.md)
- [All-arity symmetric monoidal higher functor semantics](symmetric-monoidal-semantics.md)
- [Model comparisons preserving higher categorical semantics](semantic-presentation-comparisons.md)
- [Tricategories and the boundary of strictification](../tricategories-gray-boundary.md)

## Expansion

1. The two-dimensional Serre composite, its inverse and its evaluation/adjunction/symmetry factors.
2. Pseudonaturality, monoidality, choice comparisons and preservation through structured functor comparisons.
3. The complete SO(2)-action and its trifunctor coherence.
4. The bicategory Nat(Δ,ρ) of homotopy fixed points, including tritransformations, modifications and perturbations.
5. The Serre-trivialization comparison and the framed two-dimensional evaluation comparison.
6. The separately stated all-dimensional O(n) and tangential Cobordism Hypothesis comparisons.

## Categorical SO(2) action and fixed points

The Serre automorphism is a monoidal pseudonatural equivalence of the identity on the fully dualizable core. Hesse–Valentino's construction gives the SO(2)-action ρₛ. For the full action trifunctor ρ:BΠ₂(SO(2))→Bicat and the constant trifunctor Δ at the terminal bicategory, construct Nat(Δ,ρ) with all transformation, modification and perturbation coherence.

For the Serre action, this bicategory is equivalent to the bicategory of fully dualizable objects with a 2-isomorphism Sₓ⇒idₓ, compatible equivalences and 2-isomorphisms. The comparison with evaluation of framed field theories retains the framed two-dimensional Cobordism Hypothesis and the actual equivariance comparison. The cited evaluation theorem is a bicategorical equivalence; a monoidal strengthening requires its own coherence argument.

## Higher-dimensional and tangential scope

For a symmetric monoidal (∞,n)-category with duals, or for the fully dualizable part of a general target, use the framed Cobordism Hypothesis to obtain the O(n)-action on its maximal groupoidal core. For a continuous homomorphism χ:G→O(n), the G-manifold Cobordism Hypothesis identifies symmetric monoidal field theories with genuine homotopy fixed points of that action. More general tangential data are a CW complex X with a rank-n inner-product vector bundle ζ and its principal O(n)-frame bundle, as in Lurie's Theorem 2.4.18.

This higher theorem concerns the groupoidal core. It does not assert an O(n)-action on the entire non-groupoidal target, nor derive all tangential classification from the bicategorical Serre computation alone.

## References

- Jan Hesse and Alessandro Valentino, [*The Serre automorphism via homotopy actions and the cobordism hypothesis for oriented manifolds*](https://cahierstgdc.com/wp-content/uploads/2019/04/Hesse_Valentino-LX-2.pdf), Cahiers de Topologie et Géométrie Différentielle Catégoriques 60 (2019), 194–236, Definition 2.4 and Propositions 2.8 and 2.12, pp. 199–206; Definition 4.1, Example 4.2, Theorem 4.3 and Corollary 4.4, pp. 211–215; Proposition 5.8 and Corollary 5.9, pp. 226–227. Remark 5.10 distinguishes the unproved monoidal strengthening; §7 distinguishes the homotopy-orbit conjecture from the fixed-point theorem.
- Jan Hesse, Christoph Schweigert and Alessandro Valentino, [*Frobenius algebras and homotopy fixed points of group actions on bicategories*](https://ftp.gwdg.de/pub/misc/EMIS/journals/TAC/volumes/32/18/32-18.pdf), Theory and Applications of Categories 32 (2017), 652–681, Definitions 3.7 and 3.10 and Remarks 3.13–3.16, pp. 661–670, for full action and Nat(Δ,ρ) data. Theorem 4.1, p. 671, computes the trivial SO(2)-action; it is not the general Serre-action theorem.
- Jacob Lurie, [*On the Classification of Topological Field Theories*](https://www.intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf), Current Developments in Mathematics 2008, 129–280, [DOI:10.4310/CDM.2008.v2008.n1.a3](https://doi.org/10.4310/CDM.2008.v2008.n1.a3). Corollary 2.4.10, Warning 2.4.13 and Example 2.4.14, pp. 188–189; Theorems 2.4.18 and 2.4.26, pp. 190–192; Proposition 4.2.3 and Remarks 4.2.5–4.2.7, pp. 255–256.
