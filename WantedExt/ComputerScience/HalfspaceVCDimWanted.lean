/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.PACLearning.Growth
public import CSLibExt.MachineLearning.PACLearning.HalfspaceVCDim
public import MathlibExt.Combinatorics.SetFamily.VCDim
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.SetTheory.Cardinal.ENat

@[expose] public section

open scoped InnerProductSpace

namespace Cslib.MachineLearning.PACLearning

open scoped Classical in
/-- The VC dimension as an extended natural number: the supremum of the VC dimensions
of all finite sample traces. Unbounded shattered cardinalities give `⊤`. -/
noncomputable def vcDimENat {X : Type*} (C : ConceptClass X Bool) : ℕ∞ :=
  ⨆ s : Finset X, ((traceFamily C s).vcDim : ℕ∞)

/-- The strict-positive classifiers of the functions in a real vector subspace. -/
noncomputable def positiveClass {X : Type*} (F : Submodule ℝ (X → ℝ)) :
    ConceptClass X Bool :=
  {c | ∃ f ∈ F, c = fun x => decide (0 < f x)}

/-- Homogeneous halfspaces in `ℝᵈ`, with zero values classified as negative. -/
noncomputable def homogeneousHalfspaceClass (d : ℕ) :
    ConceptClass (EuclideanSpace ℝ (Fin d)) Bool :=
  {c | ∃ w : EuclideanSpace ℝ (Fin d), c = fun x => decide (0 < ⟪w, x⟫_ℝ)}

/-- **VC dimension of halfspaces.** The strict-positive class of a real-function
subspace `F` has VC dimension `dim F`. No finiteness assumption on `X` or `F` is
needed: `vcDimENat` and `Cardinal.toENat` represent every infinite dimension by `⊤`.
Homogeneous halfspaces in `ℝᵈ` have dimension `d` and shatter the standard basis;
affine halfspaces have dimension `d + 1` and shatter the origin and standard basis.

For a linear parametrization `Φ` from a finite-dimensional real vector space `V`,
the class is the positive class of `Φ.range`, its VC dimension is `dim Φ.range`,
and every shattered finite set has at most `dim Φ.range ≤ dim V` points.
Surjective evaluation on `dim V` points gives `dim Φ.range = dim V`, shatters
those points, and gives VC dimension `dim V`. This parametrized refinement is
derived from the subspace result.

Sources: E. D. Sontag, "VC Dimension of Neural Networks", in C. M. Bishop (ed.),
*Neural Networks and Machine Learning*, Springer, 1998, pp. 69–95, Section 2,
equation (6), and Section 3, Theorem 1; S. Shalev-Shwartz and S. Ben-David,
*Understanding Machine Learning: From Theory to Algorithms*, Cambridge University
Press, 2014, Section 9.1.3, Theorems 9.2 and 9.3. -/
theorem_wanted positiveClass_vcDim {X : Type*} (F : Submodule ℝ (X → ℝ)) :
    vcDimENat (positiveClass F) = (Module.rank ℝ F).toENat ∧
    (∀ d : ℕ,
      HasFiniteVCDim (homogeneousHalfspaceClass d) ∧
      vcDim (homogeneousHalfspaceClass d) = d ∧
      SetShatters (homogeneousHalfspaceClass d)
        (Set.range fun i : Fin d => EuclideanSpace.single i (1 : ℝ))) ∧
    (∀ d : ℕ,
      HasFiniteVCDim (halfspaceClass d) ∧ vcDim (halfspaceClass d) = d + 1 ∧
      SetShatters (halfspaceClass d) ↑(halfspaceWitness d)) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Φ : V →ₗ[ℝ] (X → ℝ)),
      positiveClass Φ.range = {c | ∃ v : V, c = fun x => decide (0 < Φ v x)} ∧
      Module.finrank ℝ Φ.range ≤ Module.finrank ℝ V ∧
      HasFiniteVCDim (positiveClass Φ.range) ∧
      vcDim (positiveClass Φ.range) = Module.finrank ℝ Φ.range ∧
      (∀ W : Finset X, SetShatters (positiveClass Φ.range) ↑W →
        W.card ≤ Module.finrank ℝ Φ.range) ∧
      (∀ x : Fin (Module.finrank ℝ V) → X,
        Function.Surjective (fun v : V => fun j => Φ v (x j)) →
        Module.finrank ℝ Φ.range = Module.finrank ℝ V ∧
        vcDim (positiveClass Φ.range) = Module.finrank ℝ V ∧
        SetShatters (positiveClass Φ.range) (Set.range x)))

end Cslib.MachineLearning.PACLearning

end
