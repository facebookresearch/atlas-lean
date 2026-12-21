/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IrrationalTorus.Paths
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-!
# The natural orbit bijection and discontinuous global time
-/

public noncomputable section
open Set Function Topology
open scoped unitInterval
namespace Topology.IrrationalTorus

local notation "T" => UnitAddCircle × UnitAddCircle

/-- **The natural bijection from `ℝ ⧸ stab a z` to `orbit a z`**: the class of `t` goes to `t`
acting on `z` (the inverse of Mathlib's `AddAction.orbitEquivQuotientStabilizer`). -/
def naturalMap (a : ℝ) (z : T) : (ℝ ⧸ stab a z) ≃ orbit a z :=
  (@AddAction.orbitEquivQuotientStabilizer ℝ T _ (flow a) z).symm

lemma natural_read (a : ℝ) (z : T) (t : ℝ) :
    (naturalMap a z (QuotientAddGroup.mk t)).val = winding a t+z := by rfl

lemma natural_cont (a : ℝ) (z : T) : Continuous (naturalMap a z) := by
  apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
  apply Continuous.subtype_mk; exact (cont_winding a).add continuous_const

/-- **The canonical orbit bijection for an irrational torus winding has discontinuous inverse.**
At each basepoint the stabilizer-quotient bijection sends the class of time $t$ to translation
of the basepoint by $([t],[at])$. It is continuous, but its inverse is not continuous in the
orbit subspace topology when $a$ is irrational.

Source: Derived for the non-homeomorphism example posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.3x, printed p. 158;
29.1x(6), p. 157 gives the flow formula. -/
theorem orbit_bijection {a : ℝ} (ha : Irrational a) (z : T) : Continuous (naturalMap a z) ∧
    ¬ Continuous (naturalMap a z).symm := by
  refine ⟨natural_cont a z,fun h => (no_homeomorphism ha z).2.2.2.false ?_⟩
  exact {naturalMap a z with continuous_toFun := natural_cont a z,continuous_invFun := h}

/-- **Parametrizing an irrational orbit by time**: for irrational `a`, the bijection from `ℝ` to
`orbit a z` sending `t` to `winding a t + z`. -/
def parameter {a : ℝ} (ha : Irrational a) (z : T) : ℝ ≃ orbit a z :=
  (AddMonoidHom.ofInjective (winding_inj ha)).toEquiv.trans (translate a z).toEquiv

lemma parameter_read {a : ℝ} (ha : Irrational a) (z : T) (t : ℝ) :
    (parameter ha z t).val = winding a t+z := translate_read a z ((winding a).rangeRestrict t)

/-- **Time on an irrational orbit is discontinuous globally but continuous along every path.**
Take the unique real time of a point in a fixed irrational torus orbit, measured from the
chosen basepoint. This function is not continuous; its composite with every continuous path
into the orbit is continuous on the entire unit interval, including both endpoints.

Source: Derived for the non-homeomorphism example posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.3x, printed p. 158;
29.1x(6), p. 157 gives the flow formula. -/
theorem time_on_paths {a : ℝ} (ha : Irrational a) (z : T) : ¬ Continuous (parameter ha z).symm ∧
    ∀ p : C(I, orbit a z), Continuous ((parameter ha z).symm ∘ p) := by
  constructor
  · intro h; let e : ℝ ≃ₜ orbit a z := { parameter ha z with
        continuous_toFun := (translate a z).continuous.comp ((cont_winding a).subtype_mk _)
        continuous_invFun := h }
    exact (no_homeomorphism ha z).2.2.1 e.symm.locallyConnectedSpace
  · intro p; obtain ⟨v,h,_⟩ := path_times ha z p
    have eq : (parameter ha z).symm ∘ p = v := by
      funext t; apply (parameter ha z).injective; rw [comp_apply,Equiv.apply_symm_apply]
      exact Subtype.ext ((h t).trans (parameter_read ha z _).symm)
    rw [eq]; exact v.continuous

end Topology.IrrationalTorus
