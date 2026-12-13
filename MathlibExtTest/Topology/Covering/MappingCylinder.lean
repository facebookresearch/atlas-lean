/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.MappingCylinder
import Mathlib.Topology.Connected.TotallyDisconnected

open Set Function Topology MappingCylinder MappingCylinder.Cover
open scoped unitInterval
noncomputable section
namespace MappingCylinderCoverTest

-- Attach two arms to a single point, with two independent sheets above the whole cylinder.
private def attach : C(Bool, Unit) := .const _ ()
private def proj : C(MappingCylinder attach × Bool, MappingCylinder attach) := .fst
private lemma sheets : IsCoveringMap proj := by
  intro z
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage («I» := Bool)
    ⟨inferInstance, univ, trivial, isOpen_univ, isOpen_univ,
      (Homeomorph.Set.univ _).trans ((Homeomorph.Set.univ _).symm.prodCongr (.refl _)), fun _ ↦ rfl⟩

private def mark (a sheet : Bool) : Function.Pullback (source attach) proj :=
  ⟨(a, source attach a, sheet), rfl⟩

-- Lifting either arm keeps the sheet, even at height one. Forgetting the bottom point
-- alone is insufficient: the two arms coalesce on a sheet but different sheets do not.
private theorem reads (a s : Bool) : (endpoint attach proj sheets (mark a s)).val.2.2 = s := by
  let d := endpoint attach proj sheets
  let e := presentation attach proj sheets
  let path (t : I) := (e (cylinder d (mark a s, t))).2
  have ct : Continuous path := continuous_snd.comp (e.continuous.comp
    ((cylinder d).continuous.comp (continuous_const.prodMk continuous_id)))
  have same := ct.isConst_of_preconnectedSpace 1 0
  change (e (cylinder d (mark a s, 1))).2 = (e (source d (mark a s))).2 at same
  rw [cylinder_one, on_target, on_bottom] at same; exact same

example (a b s t : Bool) : endpoint attach proj sheets (mark a s) =
    endpoint attach proj sheets (mark b t) ↔ s = t := by
  constructor
  · intro h; exact (reads a s).symm.trans
      ((congrArg (fun z : Function.Pullback (target attach) proj ↦ z.val.2.2) h).trans (reads b t))
  · intro eq; subst t; apply Subtype.ext; refine Prod.ext (Subsingleton.elim ..) ?_
    apply Prod.ext
    · exact (endpoint attach proj sheets (mark a s)).2.symm.trans
        (endpoint attach proj sheets (mark b s)).2
    · exact (reads a s).trans (reads b s).symm

-- The forward formula tracks height and the same base arm at *every* time.
example (a s : Bool) (t : I) :
    (presentation attach proj sheets (cylinder (endpoint attach proj sheets) (mark a s, t))).1 =
      cylinder attach (a, t) := over_cylinder attach proj sheets _ _

-- Prescribing both the bottom point and target lift selects exactly one lifted bottom point,
-- even for the many-to-one attachment. This is stronger than surjectivity of the endpoint.
example (b : Bool) (c : Function.Pullback (target attach) proj) :
    ∃! a : Function.Pullback (source attach) proj,
      a.val.1 = b ∧ endpoint attach proj sheets a = c := by
  let e := bottomPullback attach proj sheets
  let z : Function.Pullback attach (coreMap attach proj) :=
    ⟨(b, c), Subsingleton.elim ..⟩
  have eq (a : Function.Pullback (source attach) proj) :
      (e a).val = (a.val.1, endpoint attach proj sheets a) :=
    bottomPullback_apply attach proj sheets a
  have one := (eq (e.symm z)).symm.trans (congrArg Subtype.val (e.apply_symm_apply z))
  refine ⟨e.symm z, ⟨congrArg Prod.fst one, congrArg Prod.snd one⟩, ?_⟩
  intro a h; apply e.injective; rw [e.apply_symm_apply]; exact Subtype.ext ((eq a).trans
    (Prod.ext h.1 h.2))

end MappingCylinderCoverTest
end
