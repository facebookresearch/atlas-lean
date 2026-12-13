/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.IntervalCompactness.Closure
import Mathlib.Tactic

/-!
# Independent coordinates of the pointwise closure
-/

public noncomputable section
open Set Topology Function Filter
open scoped unitInterval
namespace ContinuousMap.IntervalCompactness
variable (X : Type*) [TopologicalSpace X]
local notation "Q" => Quotient (Setoid.ker (stoneCechUnit : X → StoneCech X))
local notation "π" => (Quotient.mk (Setoid.ker (stoneCechUnit : X → StoneCech X)))

/-- **The pointwise closure is a full interval cube with one coordinate per functional class.**
The closure inside $[0,1]^X$ of the continuous interval-valued maps is homeomorphic to the
product of copies of the interval indexed by the equivalence classes of points having the same
Stone–Čech image. Pullback repeats a class coordinate at every point in that class.

Source: Pointwise noncompactness for interval self-maps is posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.11x, printed p. 136. The compact-open part is asked as a question. The
result here for general domains is derived. -/
def closureCube : (Q → I) ≃ₜ (closure {g : X → I | Continuous g}) where
  toFun u := ⟨u ∘ π,(closure_iff _).mpr fun _ _ h => congrArg u (Quotient.sound h)⟩
  invFun f q := f.val q.out
  left_inv u := funext fun q => congrArg u q.out_eq
  right_inv f := Subtype.ext <| funext fun x => (closure_iff _).mp f.property
    (Quotient.exact (Quotient.out_eq (π x)))
  continuous_toFun := by
    apply Continuous.subtype_mk; exact continuous_pi fun x => continuous_apply (π x)
  continuous_invFun := continuous_pi fun q => (continuous_apply q.out).comp continuous_subtype_val

lemma closureCube_read (u : Q → I) (x : X) : (closureCube X u).val x = u (π x) := by rfl

lemma discrete_classes_iff : DiscreteTopology Q ↔
    IsLocallyConstant (stoneCechUnit : X → StoneCech X) := by
  rw [discreteTopology_iff_isOpen_singleton, IsLocallyConstant.iff_isOpen_fiber_apply]
  have eq (x : X) : π ⁻¹' {π x} = stoneCechUnit ⁻¹' {stoneCechUnit x} := by
    ext y; exact Quotient.eq
  constructor
  · intro h x; rw [← eq]; exact (h _).preimage continuous_quotient_mk'
  · intro h q; obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
    exact isQuotientMap_quotient_mk'.isOpen_preimage.mp (eq x ▸ h x)

lemma pointwise_iff : CompactSpace {g : X → I // Continuous g} ↔
    IsLocallyConstant (stoneCechUnit : X → StoneCech X) := by
  change CompactSpace ↥{g : X → I | Continuous g} ↔ _
  rw [← closed_iff, ← isCompact_iff_compactSpace]
  exact ⟨IsCompact.isClosed,IsClosed.isCompact⟩

lemma pointwiseCube (h : IsLocallyConstant (stoneCechUnit : X → StoneCech X)) :
    Nonempty ((Q → I) ≃ₜ {g : X → I // Continuous g}) :=
  ⟨(closureCube X).trans (Homeomorph.setCongr ((closed_iff.mpr h).closure_eq))⟩

end ContinuousMap.IntervalCompactness
