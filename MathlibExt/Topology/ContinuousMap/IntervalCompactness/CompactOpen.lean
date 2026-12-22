/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.IntervalCompactness.Cube
public import Mathlib.Topology.CompactOpen
import Mathlib.Tactic

/-!
# Compactness of the compact-open interval mapping space
-/

public noncomputable section
open Set Topology Function
open scoped unitInterval
namespace ContinuousMap.IntervalCompactness
variable (X : Type*) [TopologicalSpace X]
local notation "Q" => Quotient (Setoid.ker (stoneCechUnit : X → StoneCech X))
local notation "π" => (Quotient.mk (Setoid.ker (stoneCechUnit : X → StoneCech X)))

-- The continuous direction always goes from compact-open to pointwise.
def forgetTopology : C(C(X, I), {g : X → I // Continuous g}) :=
  ⟨fun g => ⟨g,g.continuous⟩, continuous_coeFun.subtype_mk _⟩
lemma forget_onto : Surjective (forgetTopology X) := fun ⟨f,hf⟩ => ⟨⟨f,hf⟩,rfl⟩

/-- **Open functional classes give product coordinates for the compact-open mapping space.**
Suppose each class of points of $X$ agreeing under every continuous interval-valued map is open.
Assigning any interval value to each class gives a homeomorphism from the product of these
intervals onto $C(X,[0,1])$ with the compact-open topology.

Source: Derived here for the compact-open question in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.11x, printed p. 136. -/
def compactOpenCube (h : IsLocallyConstant (stoneCechUnit : X → StoneCech X)) :
    (Q → I) ≃ₜ C(X, I) := by
  have : DiscreteTopology Q := (discrete_classes_iff X).mpr h
  let q : C(X, Q) := ⟨π,continuous_quotient_mk'⟩
  let rep : C(Q, X) := ⟨Quotient.out,continuous_of_discreteTopology⟩
  let e : C(Q, I) ≃ₜ C(X, I) := {
    toFun g := g.comp q
    invFun f := f.comp rep
    left_inv g := ContinuousMap.ext fun a => congrArg g a.out_eq
    right_inv f := ContinuousMap.ext fun x =>
      eq_if_stoneCechUnit_eq f.continuous (Quotient.exact (π x).out_eq)
    continuous_toFun := continuous_precomp q
    continuous_invFun := continuous_precomp rep }
  exact homeoFnOfDiscrete.symm.trans e

lemma cube_value (h : IsLocallyConstant (stoneCechUnit : X → StoneCech X)) (g : Q → I) (x : X) :
    compactOpenCube X h g x = g (π x) := by rfl

/-- **Pointwise and compact-open compactness have the same exact domain criterion.**
For an arbitrary topological space $X$, each of the two mapping spaces of continuous maps to
$[0,1]$ is compact exactly when every fiber of $X\to\beta X$ is open in $X$.

Source: Pointwise noncompactness for interval self-maps is posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.11x, printed p. 136. The compact-open part is asked as a question. The
arbitrary-domain criterion is derived here. -/
theorem both_compact_iff :
    (CompactSpace {g : X → I // Continuous g} ↔
      ∀ x : X, IsOpen (stoneCechUnit ⁻¹' {stoneCechUnit x})) ∧
    (CompactSpace C(X, I) ↔ ∀ x : X, IsOpen (stoneCechUnit ⁻¹' {stoneCechUnit x})) := by
  have e := (pointwise_iff X).trans IsLocallyConstant.iff_isOpen_fiber_apply
  refine ⟨e, ⟨fun _ => e.mp ((forget_onto X).compactSpace (forgetTopology X).continuous),
    fun h => ?_⟩⟩
  exact (compactOpenCube X (IsLocallyConstant.iff_isOpen_fiber_apply.mpr h)).compactSpace

lemma same_topology (h : CompactSpace C(X, I)) : IsHomeomorph (forgetTopology X) := by
  have e : Bijective (forgetTopology X) :=
    ⟨fun _ _ he => ContinuousMap.ext (congrFun (congrArg Subtype.val he)), forget_onto X⟩
  exact isHomeomorph_iff_continuous_bijective.mpr ⟨(forgetTopology X).continuous,e⟩

end ContinuousMap.IntervalCompactness
