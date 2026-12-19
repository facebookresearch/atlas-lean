/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TDA.PersistenceIntervalSubquotient
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Basic.Real.Basic

open CategoryTheory Set MathlibExt.Topology.TDA.PersistenceInterval

universe u

variable {k : Type u} [Field k] (V : ℝ ⥤ ModuleCat.{u} k) (l u : LowerSet ℝ)
  (s t r : {a : ℝ // a ∉ l ∧ a ∈ u}) [FiniteDimensional k (V.obj s.val)]

-- The isomorphism at one index acts as the identity on every class, not just on dimensions.
example (x : Graded V l u s) : gradedEquiv V l u s s le_rfl (.of_wellFoundedLT _) x = x := by
  obtain ⟨a, rfl⟩ := ((minus V l u s).comap (plus V l u s).subtype).mkQ_surjective x
  apply gradedEquiv_mk
  change (V.map (𝟙 s.val)).hom a.val = a.val
  simp

-- Changing the index twice agrees with the single structure map from the first to last fibre.
example [FiniteDimensional k (V.obj t.val)] (hst : s.val ≤ t.val) (htr : t.val ≤ r.val)
    (x : Graded V l u s) :
    gradedEquiv V l u t r htr (.of_wellFoundedLT _)
      (gradedEquiv V l u s t hst (.of_wellFoundedLT _) x) =
    gradedEquiv V l u s r (hst.trans htr) (.of_wellFoundedLT _) x := by
  obtain ⟨a, rfl⟩ := ((minus V l u s).comap (plus V l u s).subtype).mkQ_surjective x
  let b : plus V l u t := ⟨(V.map (homOfLE hst)).hom a,
    (map_plus V l u s t hst (.of_wellFoundedLT _)).le (Submodule.mem_map_of_mem a.2)⟩
  let c : plus V l u r := ⟨(V.map (homOfLE htr)).hom b,
    (map_plus V l u t r htr (.of_wellFoundedLT _)).le (Submodule.mem_map_of_mem b.2)⟩
  simp only [Submodule.mkQ_apply]
  rw [gradedEquiv_mk V l u s t hst (.of_wellFoundedLT _) a b rfl,
    gradedEquiv_mk V l u t r htr (.of_wellFoundedLT _) b c rfl]
  symm
  apply gradedEquiv_mk
  change (V.map (homOfLE hst ≫ homOfLE htr)).hom a.val =
    (V.map (homOfLE htr)).hom ((V.map (homOfLE hst)).hom a.val)
  rw [V.map_comp]
  rfl
