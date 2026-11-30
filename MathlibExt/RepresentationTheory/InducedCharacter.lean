/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The character of an induced representation

* `Representation.finrank_ind_and_trace`: for a finite group `G`, a subgroup `S` and a
  finite-dimensional representation `ρ` of `S`, the induced representation
  `Representation.ind S.subtype ρ` has dimension `[G : S] dim ρ`, and its character is the sum of
  `χ_ρ(x g x⁻¹)` over representatives `x` of the right cosets `S x` with `x g x⁻¹ ∈ S`; when `|S|`
  is invertible this is the Frobenius formula.

The proof passes to the coinduced representation (Mathlib's `Rep.indToCoind`, an isomorphism
for finite index), identifies it with functions on the right cosets, and computes the trace
block by block.

## References

* P. Etingof et al., *Introduction to representation theory*, arXiv:0901.0827, §4.8–4.9,
  Theorem 4.32.
-/

@[expose] public section

set_option autoImplicit false

open Module

namespace Representation.InducedCharacter

variable {k G W : Type*} [Field k] [Group G] (S : Subgroup G) [AddCommGroup W] [Module k W]
  (ρ : Representation k S W)

-- The right cosets `S x` of `S`.
abbrev RightCosets : Type _ := Quotient (QuotientGroup.rightRel S)

variable {S}

-- A representative of a right coset.
noncomputable abbrev cosetRep (q : RightCosets S) : G := Quotient.out q

-- Right multiplication on the right cosets.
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

-- The coinduced functions are determined by their values on coset representatives.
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

-- The coinduced action in coordinates, as a sum of blocks.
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

-- The induced representation is isomorphic to the coinduced one.
noncomputable def indEquivCoind [S.FiniteIndex] :
    IndV S.subtype ρ ≃ₗ[k] coindV S.subtype ρ := by
  classical
  exact LinearEquiv.ofLinearMap (Rep.indToCoind (Rep.of ρ)) (Rep.coindToInd (Rep.of ρ))
    (Rep.coindToInd_indToCoind (Rep.of ρ)) (Rep.indToCoind_coindToInd (Rep.of ρ))

-- `indEquivCoind` is equivariant.
theorem indEquivCoind_conj [S.FiniteIndex] (g : G) :
    (indEquivCoind ρ).conj (ind S.subtype ρ g) = coind S.subtype ρ g := by
  classical
  have h : Rep.indToCoind (Rep.of ρ) ∘ₗ ind S.subtype ρ g =
      coind S.subtype ρ g ∘ₗ Rep.indToCoind (Rep.of ρ) := by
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
  have he : ((indEquivCoind ρ : IndV S.subtype ρ ≃ₗ[k] coindV S.subtype ρ) :
      IndV S.subtype ρ →ₗ[k] coindV S.subtype ρ) = Rep.indToCoind (Rep.of ρ) := by
    unfold indEquivCoind
    congr 1
  rw [LinearEquiv.conj_apply, he, h, LinearMap.comp_assoc, ← he,
    LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
    LinearMap.comp_id]

-- The condition `S x g = S x` on coset representatives.
theorem cosetMul_eq_iff (q : RightCosets S) (g : G) :
    cosetMul q g = q ↔ cosetRep q * g * (cosetRep q)⁻¹ ∈ S := by
  have h : cosetMul q g = Quotient.mk'' (cosetRep q * g) := by
    conv_lhs => rw [← mk_cosetRep q]
    rfl
  conv_lhs => rw [h, ← mk_cosetRep q]
  rw [Quotient.eq'', QuotientGroup.rightRel_apply, mk_cosetRep, ← inv_mem_iff]
  simp [mul_assoc]

-- The summand of the coset formula.
theorem coset_term_eq [DecidablePred (· ∈ S)] (q : RightCosets S) (g : G)
    [Decidable (cosetMul q g = q)] :
    (if cosetMul q g = q then LinearMap.trace k W (ρ ⟨_, cosetRep_mul_inv_mem q g⟩) else 0) =
      if h : cosetRep q * g * (cosetRep q)⁻¹ ∈ S then LinearMap.trace k W (ρ ⟨_, h⟩) else 0 := by
  by_cases h : cosetMul q g = q
  · have h' := (cosetMul_eq_iff q g).mp h
    simp only [h, h', ↓reduceIte, ↓reduceDIte]
  · have h' := mt (cosetMul_eq_iff q g).mpr h
    simp only [h, h', ↓reduceIte, ↓reduceDIte]

-- Characters are class functions.
theorem trace_conj_eq (s y : S) :
    LinearMap.trace k W (ρ (s * y * s⁻¹)) = LinearMap.trace k W (ρ y) := by
  rw [map_mul ρ, map_mul ρ, LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul ρ, inv_mul_cancel,
    map_one, one_mul]

-- The elements of a right coset.
noncomputable def cosetFiberEquiv (q : RightCosets S) :
    {x : G // (Quotient.mk'' x : RightCosets S) = q} ≃ S where
  toFun x := ⟨x.1 * (cosetRep q)⁻¹, by
    have := mul_inv_cosetRep_mem (S := S) x.1
    rwa [x.2] at this⟩
  invFun s := ⟨s.1 * cosetRep q, by
    conv_rhs => rw [← mk_cosetRep q]
    refine Quotient.sound' ?_
    rw [QuotientGroup.rightRel_apply]
    simp⟩
  left_inv x := by ext; simp
  right_inv s := by ext; simp

-- The Frobenius formula from the coset formula.
theorem card_mul_sum_coset_eq [Fintype G] [DecidablePred (· ∈ S)] [Fintype (RightCosets S)]
    (g : G) :
    (Nat.card S : k) * ∑ q : RightCosets S, (if h : cosetRep q * g * (cosetRep q)⁻¹ ∈ S then
      LinearMap.trace k W (ρ ⟨_, h⟩) else 0) =
      ∑ x : G, if h : x * g * x⁻¹ ∈ S then LinearMap.trace k W (ρ ⟨_, h⟩) else 0 := by
  classical
  rw [← Fintype.sum_fiberwise (fun x : G ↦ (Quotient.mk'' x : RightCosets S)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← (cosetFiberEquiv q).symm.sum_comp]
  have hterm : ∀ s : S, (if h : ((cosetFiberEquiv q).symm s).1 * g *
      ((cosetFiberEquiv q).symm s).1⁻¹ ∈ S then LinearMap.trace k W (ρ ⟨_, h⟩) else 0) =
      if h : cosetRep q * g * (cosetRep q)⁻¹ ∈ S then LinearMap.trace k W (ρ ⟨_, h⟩) else 0 := by
    intro s
    have he : ((cosetFiberEquiv q).symm s).1 * g * ((cosetFiberEquiv q).symm s).1⁻¹ =
        s.1 * (cosetRep q * g * (cosetRep q)⁻¹) * s.1⁻¹ := by
      simp [cosetFiberEquiv, mul_assoc]
    by_cases h : cosetRep q * g * (cosetRep q)⁻¹ ∈ S
    · have h' : ((cosetFiberEquiv q).symm s).1 * g * ((cosetFiberEquiv q).symm s).1⁻¹ ∈ S := by
        rw [he]; exact S.mul_mem (S.mul_mem s.2 h) (S.inv_mem s.2)
      simp only [h, h', ↓reduceDIte]
      have hs : (⟨_, h'⟩ : S) = s * ⟨_, h⟩ * s⁻¹ := Subtype.ext he
      rw [hs, trace_conj_eq]
    · have h' : ((cosetFiberEquiv q).symm s).1 * g * ((cosetFiberEquiv q).symm s).1⁻¹ ∉ S := by
        rw [he]
        intro hm
        apply h
        have := S.mul_mem (S.mul_mem (S.inv_mem s.2) hm) s.2
        simpa [mul_assoc] using this
      simp only [h, h', ↓reduceDIte]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- **Character of an induced representation.** Let `k` be a field, `G` a finite group, `S ≤ G`
a subgroup and `ρ` a representation of `S` on a finite-dimensional `k`-vector space `W`. Then the
induced representation `Representation.ind S.subtype ρ` (on `k[G] ⊗[k[S]] W`) is
finite-dimensional, of dimension `[G : S] dim W`, and its character at `g : G` is the sum of
`χ_W(x g x⁻¹)` over representatives `x` of the right cosets `S x` with `x g x⁻¹ ∈ S`. When `|S|`
is invertible in `k`, it is `|S|⁻¹ ∑_{x ∈ G, x g x⁻¹ ∈ S} χ_W(x g x⁻¹)`, the Frobenius formula.

Etingof et al., *Introduction to representation theory*, arXiv:0901.0827, Theorem 4.32. -/
theorem _root_.Representation.finrank_ind_and_trace [Fintype G] [DecidablePred (· ∈ S)]
    [Fintype (RightCosets S)] [FiniteDimensional k W] :
    FiniteDimensional k (IndV S.subtype ρ) ∧
    finrank k (IndV S.subtype ρ) = S.index * finrank k W ∧
    ∀ g : G, LinearMap.trace k _ (ind S.subtype ρ g) =
      ∑ q : RightCosets S, (if h : cosetRep q * g * (cosetRep q)⁻¹ ∈ S then
        LinearMap.trace k W (ρ ⟨_, h⟩) else 0) ∧
      ((Nat.card S : k) ≠ 0 → LinearMap.trace k _ (ind S.subtype ρ g) =
        (Nat.card S : k)⁻¹ *
          ∑ x : G, if h : x * g * x⁻¹ ∈ S then LinearMap.trace k W (ρ ⟨_, h⟩) else 0) := by
  classical
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite
  have hC : FiniteDimensional k (coindV S.subtype ρ) :=
    LinearEquiv.finiteDimensional (coindEquiv ρ).symm
  have hI : FiniteDimensional k (IndV S.subtype ρ) :=
    LinearEquiv.finiteDimensional (indEquivCoind ρ).symm
  have htr : ∀ g : G, LinearMap.trace k _ (ind S.subtype ρ g) =
      ∑ q : RightCosets S, (if h : cosetRep q * g * (cosetRep q)⁻¹ ∈ S then
        LinearMap.trace k W (ρ ⟨_, h⟩) else 0) := fun g ↦ by
    rw [← LinearMap.trace_conj' _ (indEquivCoind ρ), indEquivCoind_conj, trace_coind]
    exact Finset.sum_congr rfl fun q _ ↦ coset_term_eq ρ q g
  refine ⟨hI, ?_, fun g ↦ ⟨htr g, fun hS ↦ ?_⟩⟩
  · rw [(indEquivCoind ρ).finrank_eq, (coindEquiv ρ).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Subgroup.index_eq_card,
      Nat.card_eq_fintype_card]
    congr 1
    exact Fintype.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel S)
  · rw [← card_mul_sum_coset_eq, ← mul_assoc, inv_mul_cancel₀ hS, one_mul, htr]

end Representation.InducedCharacter
