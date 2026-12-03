/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.RepresentationTheory.Character
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The induced representation through the coinduced one

For a subgroup `S` of finite index in `G` and a representation `ρ` of `S`, this file identifies
the coinduced representation with functions on the right cosets `S x`, computes the trace of its
action block by block, bundles Mathlib's isomorphism `Rep.indToCoind` as a
`Representation.Equiv` from the induced representation to the coinduced one, and deduces the
character of the induced representation as a sum over the cosets fixed by `g`
(`Representation.InducedCharacter.character_ind`). The coset formulas built on it are in
`MathlibExt.RepresentationTheory.InducedCharacter`.
-/

@[expose] public section

set_option autoImplicit false

open Module

namespace Representation.InducedCharacter

variable {k G W : Type*} [Field k] [Group G] (S : Subgroup G) [AddCommGroup W] [Module k W]
  (ρ : Representation k S W)

/-- The right cosets `S x` of a subgroup `S`, the quotient by `QuotientGroup.rightRel S`. -/
abbrev RightCosets : Type _ := Quotient (QuotientGroup.rightRel S)

variable {S}

/-- The chosen representative `Quotient.out q` of a right coset `q`. -/
noncomputable abbrev cosetRep (q : RightCosets S) : G := Quotient.out q

/-- Right multiplication by `g` on the right cosets: `S x ↦ S x g`. -/
def cosetMul (q : RightCosets S) (g : G) : RightCosets S :=
  Quotient.map' (· * g) (fun x y h ↦ by
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa [mul_assoc] using h) q

-- `cosetMul` on a coset given by an element.
theorem cosetMul_mk (x g : G) :
    cosetMul (Quotient.mk'' x : RightCosets S) g = Quotient.mk'' (x * g) :=
  rfl

-- The coset of a representative.
theorem mk_cosetRep (q : RightCosets S) : (Quotient.mk'' (cosetRep q) : RightCosets S) = q :=
  Quotient.out_eq' q

-- `x (rep of S x)⁻¹ ∈ S`.
theorem mul_inv_cosetRep_mem (x : G) :
    x * (cosetRep (Quotient.mk'' x : RightCosets S))⁻¹ ∈ S := by
  have h : (QuotientGroup.rightRel S) (cosetRep (Quotient.mk'' x : RightCosets S)) x :=
    Quotient.exact' (mk_cosetRep _)
  rwa [QuotientGroup.rightRel_apply] at h

/-- The coinduced representation's space is identified, as a `k`-module, with functions on the
right cosets, by evaluating at the representatives `cosetRep q`. -/
noncomputable def coindEquiv : coindV S.subtype ρ ≃ₗ[k] (RightCosets S → W) where
  toFun f q := f.1 (cosetRep q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun F := ⟨fun x ↦ ρ ⟨_, mul_inv_cosetRep_mem x⟩ (F (Quotient.mk'' x)), fun s x ↦ by
    have hq : (Quotient.mk'' ((S.subtype s) * x) : RightCosets S) = Quotient.mk'' x := by
      refine Quotient.sound' ?_
      rw [QuotientGroup.rightRel_apply]
      simp
    simp only [hq, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    ext
    simp [mul_assoc]⟩
  left_inv f := by
    ext x
    have hf := f.2 ⟨_, mul_inv_cosetRep_mem x⟩ (cosetRep (Quotient.mk'' x : RightCosets S))
    simp only [Subgroup.subtype_apply, inv_mul_cancel_right] at hf
    exact hf.symm
  right_inv F := by
    funext q
    change ρ ⟨_, mul_inv_cosetRep_mem (cosetRep q)⟩ (F (Quotient.mk'' (cosetRep q))) = F q
    have h1 : (⟨_, mul_inv_cosetRep_mem (cosetRep q)⟩ : S) = 1 := by
      ext
      simp
    rw [h1, map_one, one_apply_eq_self, mk_cosetRep]

-- `rep(q) g rep(q g)⁻¹ ∈ S`.
theorem cosetRep_mul_inv_mem (q : RightCosets S) (g : G) :
    cosetRep q * g * (cosetRep (cosetMul q g))⁻¹ ∈ S := by
  have h : cosetMul q g = Quotient.mk'' (cosetRep q * g) := by
    conv_lhs => rw [← mk_cosetRep q]
    rfl
  rw [h]
  exact mul_inv_cosetRep_mem _

-- The coinduced action in coordinates.
theorem coindEquiv_coind (g : G) (f : coindV S.subtype ρ) (q : RightCosets S) :
    coindEquiv ρ (coind S.subtype ρ g f) q =
      ρ ⟨_, cosetRep_mul_inv_mem q g⟩ (coindEquiv ρ f (cosetMul q g)) := by
  change f.1 (cosetRep q * g) = ρ _ (f.1 (cosetRep (cosetMul q g)))
  rw [← f.2]
  simp

/-- The action of `g` on the coinduced representation in the coordinates of `coindEquiv`: the
block at `q` is `ρ (rep(q) g rep(q g)⁻¹)` applied to the coordinate at `q g`
(`coindEquiv_conj`). -/
noncomputable def coindBlocks [Fintype (RightCosets S)] [DecidableEq (RightCosets S)] (g : G) :
    (RightCosets S → W) →ₗ[k] (RightCosets S → W) :=
  ∑ q, LinearMap.single k (fun _ ↦ W) q ∘ₗ ρ ⟨_, cosetRep_mul_inv_mem q g⟩ ∘ₗ
    LinearMap.proj (cosetMul q g)

-- Conjugating the coinduced action by `coindEquiv`.
theorem coindEquiv_conj [Fintype (RightCosets S)] [DecidableEq (RightCosets S)] (g : G) :
    (coindEquiv ρ).conj (coind S.subtype ρ g) = coindBlocks ρ g := by
  refine LinearMap.ext fun F ↦ funext fun q ↦ ?_
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, coindEquiv_coind, LinearEquiv.apply_symm_apply]
  simp only [coindBlocks, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.coe_proj,
    Function.eval, Finset.sum_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

-- The trace of the coinduced action.
theorem trace_coind [Fintype (RightCosets S)] [DecidableEq (RightCosets S)]
    [FiniteDimensional k W] (g : G) :
    LinearMap.trace k _ (coind S.subtype ρ g) =
      ∑ q : RightCosets S, if cosetMul q g = q then
        LinearMap.trace k W (ρ ⟨_, cosetRep_mul_inv_mem q g⟩) else 0 := by
  rw [← LinearMap.trace_conj' _ (coindEquiv ρ), coindEquiv_conj, coindBlocks, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  split_ifs with h
  · have hid : LinearMap.proj (cosetMul q g) ∘ₗ LinearMap.single k (fun _ ↦ W) q =
        LinearMap.id := by
      rw [h]; exact LinearMap.proj_comp_single_same _ _ _
    rw [hid, LinearMap.comp_id]
  · have h0 : LinearMap.proj (cosetMul q g) ∘ₗ LinearMap.single k (fun _ ↦ W) q = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      simp [h]
    rw [h0, LinearMap.comp_zero, map_zero]

/-- For `S` of finite index, Mathlib's isomorphism `Rep.indToCoind` from the induced to the
coinduced representation, as an equivalence of representations. -/
noncomputable def indEquivCoind [S.FiniteIndex] :
    (ind S.subtype ρ).Equiv (coind S.subtype ρ) := by
  classical
  refine Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (Rep.indToCoind (Rep.of ρ)) (Rep.coindToInd (Rep.of ρ))
      (Rep.coindToInd_indToCoind (Rep.of ρ)) (Rep.indToCoind_coindToInd (Rep.of ρ))) fun g ↦ ?_
  change Rep.indToCoind (Rep.of ρ) ∘ₗ ind S.subtype ρ g =
    coind S.subtype ρ g ∘ₗ Rep.indToCoind (Rep.of ρ)
  ext x a y
  simp only [ind_apply, LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply,
    TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, Coinvariants.map_mk, IntertwiningMap.coe_mk,
    LinearMap.rTensor_tmul, MonoidAlgebra.mapDomainLinearMap_single, Coinvariants.lift_mk,
    TensorProduct.lift.tmul, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, one_smul, coind_apply]
  change (Rep.indToCoindAux (Rep.of ρ) (x * g⁻¹) a) y =
    (Rep.indToCoindAux (Rep.of ρ) x a) (y * g)
  simp only [Rep.indToCoindAux, LinearMap.pi_apply]
  have hrel : (QuotientGroup.rightRel S).r y (x * g⁻¹) ↔
      (QuotientGroup.rightRel S).r (y * g) x := by
    simp only [QuotientGroup.rightRel_apply, mul_inv_rev, mul_assoc]
  split_ifs with h1 h2 h2
  · congr 2
    ext
    simp [mul_assoc]
  · exact absurd (hrel.mp h1) h2
  · exact absurd (hrel.mpr h2) h1
  · rfl

-- The character of the induced representation, from the coinduced one.
theorem character_ind [S.FiniteIndex] [Fintype (RightCosets S)] [DecidableEq (RightCosets S)]
    [FiniteDimensional k W] (g : G) :
    (ind S.subtype ρ).character g = ∑ q : RightCosets S, if cosetMul q g = q then
      ρ.character ⟨_, cosetRep_mul_inv_mem q g⟩ else 0 := by
  rw [char_iso (indEquivCoind ρ)]
  exact trace_coind ρ g

end Representation.InducedCharacter
