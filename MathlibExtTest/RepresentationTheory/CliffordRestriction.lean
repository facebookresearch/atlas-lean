/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.RepresentationTheory.CliffordRestriction
import Mathlib.Algebra.Field.ZMod
import Mathlib.RepresentationTheory.Rep.Res

/-! # Tests for Clifford's restriction theorem -/

noncomputable section

open scoped MonoidAlgebra

namespace MathlibExtTest.RepresentationTheory.CliffordRestriction

-- The tested statement restricts to the actual subgroup, not back to the ambient group.
example {k G : Type*} [Field k] [Group G] [Finite G] (X : Rep k G)
    [IsSimpleModule k[G] X.ρ.asModule] (N : Subgroup G) [N.Normal] :
    IsSemisimpleModule k[N] (Rep.res N.subtype X).ρ.asModule :=
  Representation.isSemisimpleModule_asModule_comp_subtype X.ρ N

private abbrev C₂ := Multiplicative (ZMod 2)

private def trivialModular : Representation (ZMod 2) C₂ (ZMod 2) :=
  Representation.trivial (ZMod 2) C₂ (ZMod 2)

-- A field is a simple module over itself; restricting scalars embeds the submodule lattice.
private theorem simple_trivialModular : IsSimpleModule (ZMod 2)[C₂] trivialModular.asModule := by
  let _ : IsSimpleModule (ZMod 2) trivialModular.asModule := by
    change IsSimpleModule (ZMod 2) (ZMod 2)
    exact isSimpleModule_self_iff_isUnit.mpr ⟨inferInstance, fun _ h ↦ isUnit_iff_ne_zero.mpr h⟩
  let _ : Nontrivial trivialModular.asModule :=
    IsSimpleModule.nontrivial (ZMod 2) trivialModular.asModule
  apply (isSimpleModule_iff ..).mpr
  refine ⟨fun S ↦ ?_⟩
  let r := Submodule.restrictScalars (ZMod 2) (R := (ZMod 2)[C₂]) (M := trivialModular.asModule)
  have inj := Submodule.restrictScalars_injective (ZMod 2) (ZMod 2)[C₂] trivialModular.asModule
  obtain h | h := IsSimpleOrder.eq_bot_or_eq_top (r S)
  · exact Or.inl (inj (h.trans (Submodule.restrictScalars_bot ..).symm))
  · exact Or.inr (inj (h.trans (Submodule.restrictScalars_top ..).symm))

-- The characteristic divides the group order, so Maschke's characteristic hypothesis cannot help.
example : IsSemisimpleModule (ZMod 2)[(⊤ : Subgroup C₂)]
    (Rep.res (⊤ : Subgroup C₂).subtype (Rep.of trivialModular)).ρ.asModule := by
  let _ := simple_trivialModular
  exact Representation.isSemisimpleModule_asModule_comp_subtype trivialModular ⊤

-- The line at the identity in the regular representation is stable under the trivial subgroup.
private def identityLine {k G : Type*} [Field k] [Group G] :
    Subrepresentation ((Representation.leftRegular k G).comp (⊥ : Subgroup G).subtype) where
  toSubmodule := Submodule.span k {MonoidAlgebra.single (1 : G) 1}
  apply_mem_toSubmodule n x hx := by
    have hn : (n : G) = 1 := n.property
    change Representation.leftRegular k G (n : G) x ∈ _
    rw [hn, map_one, one_apply_eq_self]
    exact hx

-- A nonidentity group element moves this line to a different line, not to itself.
example {k G : Type*} [Field k] [Group G] (g : G) (hg : g ≠ 1) :
    (Representation.normalTranslate (Representation.leftRegular k G) ⊥ g identityLine).toSubmodule
      ≠ (identityLine (k := k) (G := G)).toSubmodule := by
  classical
  intro h
  have hm : MonoidAlgebra.single g (1 : k) ∈ (identityLine (k := k) (G := G)).toSubmodule := by
    rw [← h]
    change MonoidAlgebra.single g (1 : k) ∈
      (identityLine (k := k) (G := G)).toSubmodule.map (Representation.leftRegular k G g)
    refine ⟨MonoidAlgebra.single 1 1, Submodule.subset_span (Set.mem_singleton _), ?_⟩
    rw [Representation.ofMulAction_single, smul_eq_mul, mul_one]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  have hc := congrArg (fun z : k[G] ↦ z.coeff g) ha
  simp [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hg] at hc

end MathlibExtTest.RepresentationTheory.CliffordRestriction
