/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.VectorExpectedUtility

/-!
# Tests for vector expected utility

Simple acts, their mixtures, and an expected-utility preference on a one-point state space, which
has a sharp VEU representation with no adjustment factors.
-/

@[expose] public section

namespace DomainsTest.Economics.VectorExpectedUtility

open MeasureTheory Domains.Economics.VectorExpectedUtility
open scoped unitInterval

noncomputable section

/-- The consequences are all the real numbers. -/
def reals : ConsequenceSet ℝ := ⟨Set.univ, convex_univ⟩

/-- The mixture of two real consequences is the convex combination. -/
theorem mix_val (α : I) (x y : reals) :
    ((reals.mix α x y : reals) : ℝ) = α * x + (1 - (α : ℝ)) * y := by
  simp [ConsequenceSet.mix]

/-- The mixture of two constant acts is the constant act of the mixture. -/
theorem mix_const {Ω : Type*} [MeasurableSpace Ω] (α : I) (x y : reals) :
    SimpleAct.mix α (SimpleAct.const x : SimpleAct Ω reals) (SimpleAct.const y) =
      SimpleAct.const (reals.mix α x y) :=
  SimpleAct.ext rfl

/-- The two-valued act yields its first consequence on the event. -/
theorem ite_apply_of_mem {Ω : Type*} [MeasurableSpace Ω] (E : Set Ω) (hE : MeasurableSet E)
    (x y : reals) {ω : Ω} (h : ω ∈ E) : SimpleAct.ite E hE x y ω = x := by
  simp [SimpleAct.ite, h]

/-- The two-valued act yields its second consequence off the event. -/
theorem ite_apply_of_not_mem {Ω : Type*} [MeasurableSpace Ω] (E : Set Ω) (hE : MeasurableSet E)
    (x y : reals) {ω : Ω} (h : ω ∉ E) : SimpleAct.ite E hE x y ω = y := by
  simp [SimpleAct.ite, h]

/-- Indifference is symmetric, and reflexive for a reflexive preference. -/
theorem indiff_symm {Ω : Type*} [MeasurableSpace Ω]
    {R : SimpleAct Ω reals → SimpleAct Ω reals → Prop} {f g : SimpleAct Ω reals}
    (h : Indiff R f g) : Indiff R g f :=
  ⟨h.2, h.1⟩

/-- The expected-utility preference on the one-point state space: `f ≿ g` when the consequence of
`f` is at least that of `g`. -/
def euPref (f g : SimpleAct Unit reals) : Prop :=
  ((g () : reals) : ℝ) ≤ ((f () : reals) : ℝ)

/-- The point mass at the only state. -/
def pointMass : ProbabilityMeasure Unit := ⟨Measure.dirac (), inferInstance⟩

theorem adjVec_zero (p : ProbabilityMeasure Unit) (ζ : ℕ → Unit → ℝ) (a : Unit → ℝ) :
    adjVec p 0 ζ a = 0 := by
  funext i
  simp [adjVec]

/-- The expected-utility preference has the VEU representation `(id, δ, 0, ·, 0)`, with no
adjustment factors. -/
theorem isVEURepresentation_euPref :
    IsVEURepresentation euPref (fun x : reals => (x : ℝ)) pointMass 0 (fun _ _ => 0)
      (fun _ => 0) where
  affine α x y := by simp [ConsequenceSet.mix]
  nonconstant := ⟨⟨0, trivial⟩, ⟨1, trivial⟩, by simp⟩
  factor_bounded i hi := by simp at hi
  factor_uniformly_bounded h := by simp at h
  factor_mean_zero i hi := by simp at hi
  adjustment_zero := rfl
  adjustment_symm _ := rfl
  monotone f g h := by
    simp only [veuValue, pointMass]
    simp [h ()]
  represents f g := by
    simp [veuValue, pointMass, euPref]

/-- The representation is sharp, since there are no adjustment factors. -/
theorem isSharp_euPref :
    IsSharp euPref (fun x : reals => (x : ℝ)) pointMass 0 (fun _ _ => 0) where
  orthonormal i j hi := by simp at hi
  crisp_zero f _ := adjVec_zero _ _ _

theorem hasSharpVEURepresentation_euPref : HasSharpVEURepresentation euPref :=
  ⟨_, _, _, _, _, isVEURepresentation_euPref, isSharp_euPref⟩

/-- The expected-utility preference is complete and transitive. -/
theorem weakOrder_euPref : WeakOrder euPref :=
  ⟨fun _ _ => le_total _ _, fun _ _ _ hfg hgh => le_trans hgh hfg⟩

/-- The expected-utility preference is monotone. -/
theorem monotonicity_euPref : Monotonicity euPref :=
  fun _ _ h => h ()

/-- The expected-utility preference is nondegenerate. -/
theorem nondegeneracy_euPref : Nondegeneracy euPref := by
  intro h
  have := h (SimpleAct.const ⟨0, trivial⟩) (SimpleAct.const ⟨1, trivial⟩)
  simp [euPref, SimpleAct.const] at this
  norm_num at this

end

end DomainsTest.Economics.VectorExpectedUtility
