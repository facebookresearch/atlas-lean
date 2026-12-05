/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Semidirect products by finite cyclic groups

Two actions of a finite cyclic group on the same group give isomorphic semidirect products
if their images in the automorphism group are conjugate. Finiteness lets a change of generator
in the common image lift to a change of generator in the acting group, even for nonfaithful
actions.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01,
  Lemma 3.19, p. 50.
-/

@[expose] public section

namespace SemidirectProduct

private theorem exists_comp_eq_of_range_eq {Q H : Type*} [Group Q] [Finite Q] [IsCyclic Q]
    [Group H] (f f' : Q →* H) (h : f.range = f'.range) :
    ∃ β : MulAut Q, f = f'.comp β.toMonoidHom := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  have gpow (q : Q) : ∃ k : ℕ, g ^ k = q :=
    (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg q)
  have hgc := orderOf_eq_card_of_forall_mem_zpowers hg
  have hf : f g ∈ f'.range := h ▸ ⟨g, rfl⟩
  have hf' : f' g ∈ f.range := h.symm ▸ ⟨g, rfl⟩
  obtain ⟨q, hq⟩ := hf
  obtain ⟨q', hq'⟩ := hf'
  obtain ⟨i, rfl⟩ := gpow q
  obtain ⟨j, rfl⟩ := gpow q'
  rw [map_pow] at hq hq'
  have hexp : (f' g) ^ (i * j) = f' g := by
    rw [pow_mul, hq, hq']
  have hmod : i * j ≡ 1 [MOD orderOf (f' g)] :=
    pow_eq_pow_iff_modEq.mp (hexp.trans (pow_one (f' g)).symm)
  have hmul : (i : ZMod (orderOf (f' g))) * j = 1 := by
    rw [← Nat.cast_mul, ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have hd := orderOf_map_dvd f' g
  let : NeZero (orderOf g) := ⟨(isOfFinOrder_of_finite g).orderOf_pos.ne'⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd (IsUnit.of_mul_eq_one _ hmul).unit
  let k := (u : ZMod (orderOf g)).val
  have hk : (k : ZMod (orderOf (f' g))) = i := by
    rw [show (k : ZMod (orderOf (f' g))) = (u : ZMod (orderOf g)).cast from ZMod.natCast_val _,
      ← ZMod.unitsMap_val hd, hu, IsUnit.unit_spec]
  have hkg : (f' g) ^ k = f g :=
    (pow_eq_pow_iff_modEq.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp hk)).trans hq
  have hcop : (Nat.card Q).Coprime k := hgc ▸ (ZMod.val_coe_unit_coprime u).symm
  let : CommGroup Q := IsCyclic.commGroup
  let β : MulAut Q := { powCoprime hcop with map_mul' := fun a b ↦ mul_pow a b k }
  refine ⟨β, MonoidHom.ext fun q ↦ ?_⟩
  obtain ⟨n, rfl⟩ := gpow q
  change f (g ^ n) = f' (β (g ^ n))
  rw [map_pow f, map_pow β, map_pow f']
  change f g ^ n = f' (g ^ k) ^ n
  rw [map_pow, hkg]

/-- Actions of a finite cyclic group with conjugate images in the automorphism group of `N`
give isomorphic semidirect products. The hypothesis says that conjugating every automorphism in
`θ.range` by a single `α` yields `θ'.range`. -/
theorem nonempty_mulEquiv_of_conjugate_range {N Q : Type*} [Group N] [Group Q] [Finite Q]
    [IsCyclic Q] (θ θ' : Q →* MulAut N)
    (h : ∃ α : MulAut N, θ.range.map (MulAut.congr α).toMonoidHom = θ'.range) :
    Nonempty ((N ⋊[θ] Q) ≃* (N ⋊[θ'] Q)) := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨β, hβ⟩ := exists_comp_eq_of_range_eq ((MulAut.congr α).toMonoidHom.comp θ) θ'
    ((MonoidHom.range_comp _ _).trans hα)
  refine ⟨congr α β fun q ↦ ?_⟩
  have hq : MulAut.congr α (θ q) = θ' (β q) := DFunLike.congr_fun hβ q
  apply MulEquiv.ext
  intro n
  change α (θ q n) = θ' (β q) (α n)
  simpa [MulAut.congr] using DFunLike.congr_fun hq (α n)

end SemidirectProduct
