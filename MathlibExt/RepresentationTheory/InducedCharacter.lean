/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.InducedCharacterCoinduced
public import MathlibExt.RepresentationTheory.ClassFunctionInduced
public import MathlibExt.RepresentationTheory.CoinducedFiniteRank
import Mathlib.Tactic.Group

/-!
# The character of an induced representation

* `Representation.finrank_ind_and_character`: for a finite group `G`, a subgroup `S` and a
  finite-dimensional representation `ρ` of `S`, the induced representation
  `Representation.ind S.subtype ρ` has dimension `[G : S] dim ρ`, and its character is the sum of
  `χ_ρ(x g x⁻¹)` over the representatives `x`, in any system of representatives of the right
  cosets `S x`, with `x g x⁻¹ ∈ S`; when `|S|` is invertible it is the induced class function
  `ClassFunction.induced`, the Frobenius formula.

The proof passes to the coinduced representation
(`MathlibExt.RepresentationTheory.InducedCharacterCoinduced`), where the trace is computed block
by block over the right cosets.

## References

* P. Etingof et al., *Introduction to representation theory*, arXiv:0901.0827v5, §4.8–4.9:
  Definition 4.28 and Remark 4.30 (pp. 54–55), Theorem 4.32 and the remark after it (p. 55).
-/

@[expose] public section

set_option autoImplicit false

open Module

namespace Representation.InducedCharacter

variable {k G W : Type*} [Field k] [Group G] {S : Subgroup G} [AddCommGroup W] [Module k W]
  (ρ : Representation k S W)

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
    (if cosetMul q g = q then ρ.character ⟨_, cosetRep_mul_inv_mem q g⟩ else 0) =
      if h : cosetRep q * g * (cosetRep q)⁻¹ ∈ S then ρ.character ⟨_, h⟩ else 0 := by
  by_cases h : cosetMul q g = q
  · have h' := (cosetMul_eq_iff q g).mp h
    simp only [h, h', ↓reduceIte, ↓reduceDIte]
  · have h' := mt (cosetMul_eq_iff q g).mpr h
    simp only [h, h', ↓reduceIte, ↓reduceDIte]

-- The summand of the coset formula does not depend on the representative of the coset.
theorem term_eq_of_mk_eq [DecidablePred (· ∈ S)] {x y : G}
    (hxy : (Quotient.mk'' x : RightCosets S) = Quotient.mk'' y) (g : G) :
    (if h : x * g * x⁻¹ ∈ S then ρ.character ⟨_, h⟩ else 0) =
      if h : y * g * y⁻¹ ∈ S then ρ.character ⟨_, h⟩ else 0 := by
  have hs : x * y⁻¹ ∈ S := by
    have h := Quotient.exact' hxy
    rw [QuotientGroup.rightRel_apply] at h
    simpa using S.inv_mem h
  have he : x * g * x⁻¹ = (x * y⁻¹) * (y * g * y⁻¹) * (x * y⁻¹)⁻¹ := by group
  by_cases h : y * g * y⁻¹ ∈ S
  · have h' : x * g * x⁻¹ ∈ S := by
      rw [he]; exact S.mul_mem (S.mul_mem hs h) (S.inv_mem hs)
    rw [dite_eq_left h, dite_eq_left h']
    have hc : (⟨_, h'⟩ : S) = ⟨_, hs⟩ * ⟨_, h⟩ * (⟨_, hs⟩ : S)⁻¹ := Subtype.ext he
    rw [hc, char_conj]
  · have h' : x * g * x⁻¹ ∉ S := fun hm ↦ h (by
      have he' : y * g * y⁻¹ = (x * y⁻¹)⁻¹ * (x * g * x⁻¹) * (x * y⁻¹) := by group
      rw [he']; exact S.mul_mem (S.mul_mem (S.inv_mem hs) hm) hs)
    rw [dite_eq_right h, dite_eq_right h']

-- The coset formula for any system of representatives.
theorem character_ind_eq_sum [S.FiniteIndex] [Fintype (RightCosets S)] [DecidablePred (· ∈ S)]
    [FiniteDimensional k W] (r : RightCosets S → G)
    (hr : ∀ q, (Quotient.mk'' (r q) : RightCosets S) = q) (g : G) :
    (ind S.subtype ρ).character g =
      ∑ q, if h : r q * g * (r q)⁻¹ ∈ S then ρ.character ⟨_, h⟩ else 0 := by
  classical
  rw [character_ind]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [coset_term_eq ρ q g]
  exact term_eq_of_mk_eq ρ ((mk_cosetRep q).trans (hr q).symm) g

/-- The elements of the right coset `q` correspond to the elements of `S`, by
`x ↦ x (cosetRep q)⁻¹`. -/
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

-- The sum over the group from the sum over the right cosets.
theorem card_mul_sum_coset_eq [Fintype G] [DecidablePred (· ∈ S)] [Fintype (RightCosets S)]
    (g : G) :
    (Nat.card S : k) * ∑ q : RightCosets S, (if h : cosetRep q * g * (cosetRep q)⁻¹ ∈ S then
      ρ.character ⟨_, h⟩ else 0) =
      ∑ x : G, if h : x * g * x⁻¹ ∈ S then ρ.character ⟨_, h⟩ else 0 := by
  classical
  rw [← Fintype.sum_fiberwise (fun x : G ↦ (Quotient.mk'' x : RightCosets S)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_eq_card_nsmul fun x _ ↦ term_eq_of_mk_eq ρ (x.2.trans (mk_cosetRep q).symm) g,
    Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_congr (cosetFiberEquiv q),
    nsmul_eq_mul]

-- The Frobenius formula: the character is main's induced class function.
theorem character_ind_eq_induced [Fintype G] [DecidablePred (· ∈ S)]
    [FiniteDimensional k W] [NeZero (Nat.card S : k)] (g : G) :
    (ind S.subtype ρ).character g =
      ClassFunction.induced S (fun x ↦ if h : x ∈ S then ρ.character ⟨x, h⟩ else 0) g := by
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite
  let _ : Fintype (RightCosets S) := Fintype.ofFinite _
  have hsum : (∑ x : G, if x⁻¹ * g * x ∈ S then
      (fun y ↦ if h : y ∈ S then ρ.character ⟨y, h⟩ else 0) (x⁻¹ * g * x) else 0) =
      ∑ y : G, if h : y * g * y⁻¹ ∈ S then ρ.character ⟨_, h⟩ else 0 :=
    Fintype.sum_equiv (Equiv.inv G) _ _ fun x ↦ by
      simp only [Equiv.inv_apply, inv_inv]
      split_ifs <;> rfl
  rw [ClassFunction.induced_apply]
  refine (character_ind_eq_sum ρ cosetRep mk_cosetRep g).trans ?_
  have hc := hsum.trans (card_mul_sum_coset_eq ρ g).symm
  refine Eq.trans ?_ (congrArg (HMul.hMul ((Nat.card S : k)⁻¹)) hc).symm
  rw [inv_mul_cancel_left₀ (NeZero.ne _)]

/-- **Character of an induced representation.** Let `k` be a field, `G` a finite group, `S ≤ G`
a subgroup and `ρ` a representation of `S` on a finite-dimensional `k`-vector space `W`. Then the
induced representation `Representation.ind S.subtype ρ` (on `k[G] ⊗[k[S]] W`) is
finite-dimensional, of dimension `[G : S] dim W`, and for every system of representatives `r` of
the right cosets `S x` its character at `g : G` is the sum of `χ_W(r g r⁻¹)` over the
representatives `r` with `r g r⁻¹ ∈ S`. When `|S|` is invertible in `k`, it is
`|S|⁻¹ ∑_{x ∈ G, x⁻¹ g x ∈ S} χ_W(x⁻¹ g x)`, the induced class function
`ClassFunction.induced` (the Frobenius formula).

Source: E. Kowalski, *An Introduction to the Representation Theory of Groups*, Graduate Studies in
Mathematics 155 (American Mathematical Society, 2014); in the author's 2025 notes, the function
model (2.22), Propositions 2.3.11 and 2.3.15, and Proposition 2.7.43 with formula (2.49), over any
field.

Source: P. Webb, *A Course in Finite Group Representation Theory* (Cambridge University Press,
2016), Proposition 4.3.1, the structure of $RG \otimes_{RH} V$ over any commutative ring $R$.

Source: P. Etingof et al., *Introduction to representation theory*, arXiv:0901.0827v5, Remark 4.30
and Theorem 4.32 with the remark after it (p. 55), for an algebraically closed field, its standing
assumption (§1.2). -/
theorem _root_.Representation.finrank_ind_and_character [Fintype G] [DecidablePred (· ∈ S)]
    [Fintype (RightCosets S)] [FiniteDimensional k W] :
    FiniteDimensional k (IndV S.subtype ρ) ∧
    finrank k (IndV S.subtype ρ) = S.index * finrank k W ∧
    (∀ (r : RightCosets S → G), (∀ q, (Quotient.mk'' (r q) : RightCosets S) = q) → ∀ g : G,
      (ind S.subtype ρ).character g =
        ∑ q, if h : r q * g * (r q)⁻¹ ∈ S then ρ.character ⟨_, h⟩ else 0) ∧
    ∀ [NeZero (Nat.card S : k)] (g : G), (ind S.subtype ρ).character g =
      ClassFunction.induced S (fun x ↦ if h : x ∈ S then ρ.character ⟨x, h⟩ else 0) g := by
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite
  obtain ⟨hC, hd⟩ := Rep.finiteDimensional_coind_and_finrank_coind_eq_index_mul S (Rep.of ρ)
  refine ⟨LinearEquiv.finiteDimensional (indEquivCoind ρ).toLinearEquiv.symm, ?_,
    fun r hr g ↦ character_ind_eq_sum ρ r hr g, fun g ↦ character_ind_eq_induced ρ g⟩
  rw [(indEquivCoind ρ).toLinearEquiv.finrank_eq]
  exact hd

end Representation.InducedCharacter
