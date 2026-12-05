# The unique nondegenerate decomposition of a simplex

Every n-simplex σ of a simplicial set has a unique expression α*τ, where α:[n]↠[m] is order-preserving and surjective and τ is a nondegenerate m-simplex. The corresponding nondegenerate simplex and surjection are both part of the uniqueness.

## Proof sketch

Use the exact simplicial splitting, whose components are indexed by nondegenerate simplices and epimorphisms in the simplex category. Face and degeneracy identities reduce an arbitrary composite degeneracy to its unique ordered surjection; the native splitting proves the component maps are bijective.

## Sources

- The mathlib Community, mathlib4, exact pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Splitting.lean), SSet.splitting and its native decomposition isomorphisms.
- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983) — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Chapter12, simplicial-set decomposition and Theorem12.17.
