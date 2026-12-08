/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.FiniteEtaleFibreFunctor

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.ArithmeticFundamentalGroupWanted

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

universe u

/-- **The arithmetic fundamental group is the automorphism group of the fibre functor.**
For a connected scheme `X` and a geometric point `x : Spec Ω ⟶ X` with `Ω` algebraically
closed, inclusion of finite sets into sets identifies `Aut (fintypeFibreFunctor x)`, with
Mathlib's topology, with `ArithmeticFundamentalGroup x`, with the fibre automorphism topology,
as topological groups. The component formula identifies the map and its action on every fibre.
Both groups consist of the same natural families of permutations, and both topologies are
induced by evaluation into the product of the discrete permutation groups of the finite fibres.

Source: The Stacks Project, Definition 58.6.1 (Tag 0BNC) and Lemma 58.3.1 (Tag 0BMR),
at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`:
https://stacks.math.columbia.edu/tag/0BNC and https://stacks.math.columbia.edu/tag/0BMR.
Mathlib's `CategoryTheory.PreGaloisCategory.autEmbedding` topology is as defined in
`Mathlib/CategoryTheory/Galois/Topology.lean` at revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. -/
public theorem_wanted aut_fintypeFibreFunctor_equiv_arithmeticFundamentalGroup
    (X : Scheme.{u}) [ConnectedSpace X] (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) :
    ∃ e : Aut (fintypeFibreFunctor x) ≃ₜ* ArithmeticFundamentalGroup x,
      (∀ (σ : Aut (fintypeFibreFunctor x)) (Y : FiniteEtaleOver X),
        (e σ).asIso.hom.app Y = FintypeCat.incl.map (σ.asIso.hom.app Y)) ∧
      (inferInstance : TopologicalSpace (Aut (fintypeFibreFunctor x))) =
        TopologicalSpace.induced
          (fun σ ↦ componentEmbedding (fibreFunctor x) (e σ))
          (fibrePermutationTopology (fibreFunctor x)) ∧
      (inferInstance : TopologicalSpace (ArithmeticFundamentalGroup x)) =
        fibreAutomorphismTopology (fibreFunctor x)

end WantedExt.AlgebraicGeometry.ArithmeticFundamentalGroupWanted
