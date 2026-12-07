/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerTupleLeastOrder
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.OrderOfElement

/-!
# Cardinalities of the least-order strata of prime-power tuples

The stratum at positive order is the complement of the image of the adjacent native order
inclusion. At order zero it is the whole order-zero locus. The cardinality of a positive
stratum is the difference of the sizes of the two adjacent tuple disks.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonObj AddMonObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

variable {p n : ℕ} [CommRingObj (C := Type) (ZMod (p ^ n))]

local notation "A" => ZMod (p ^ n)
local notation "D[" k "," r "]" => higherInfinitesimalsTuple A k r

/-- The least-order stratum within the actual order-`k` tuple locus. At a successor order it
omits the literal image of the order inclusion from the preceding locus. -/
def leastOrderStratum : (k r : ℕ) → Set D[k,r]
  | 0, _ => Set.univ
  | k + 1, r => (Set.range (orderInclusion A r (Nat.le_succ k)))ᶜ

private theorem coords_injective (k r : ℕ) :
    Function.Injective (fun x : D[k,r] ↦ fun i : Fin r ↦ coord A k r i x) := by
  intro x y h
  let f : PUnit ⟶ D[k,r] := ↾fun _ ↦ x
  let g : PUnit ⟶ D[k,r] := ↾fun _ ↦ y
  have he : f = g := hom_ext A k r (fun i ↦
    ConcreteCategory.ext_apply fun _ ↦ congrFun h i)
  exact ConcreteCategory.congr_hom he PUnit.unit

private theorem realizes_iff_range (r : ℕ) {k l : ℕ} (h : k ≤ l) (x : D[l,r]) :
    (∃ y : D[k,r], ∀ i, coord A k r i y = coord A l r i x) ↔
      x ∈ Set.range (orderInclusion A r h) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, coords_injective l r (funext fun i ↦ ?_)⟩
    exact (ConcreteCategory.congr_hom (orderInclusion_coord A r h i) y).trans (hy i)
  · rintro ⟨y, rfl⟩
    exact ⟨y, fun i ↦ (ConcreteCategory.congr_hom (orderInclusion_coord A r h i) y).symm⟩

/-- Membership in the stratum is equivalent to leastness among the actual orders that realize
the same coordinate family. -/
theorem mem_leastOrderStratum_iff (k r : ℕ) (x : D[k,r]) :
    x ∈ leastOrderStratum (p := p) (n := n) k r ↔
      IsLeast {l : ℕ | ∃ y : D[l,r], ∀ i, coord A l r i y = coord A k r i x} k := by
  constructor
  · intro hx
    refine ⟨⟨x, fun _ ↦ rfl⟩, fun l hl ↦ ?_⟩
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      by_contra h
      have hk : l ≤ k := by omega
      obtain ⟨z, hz⟩ := (realizes_iff_range r (Nat.le_succ k) x).mp (by
        rcases hl with ⟨y, hy⟩
        refine ⟨orderInclusion A r hk y, fun i ↦ ?_⟩
        exact (ConcreteCategory.congr_hom (orderInclusion_coord A r hk i) y).trans (hy i))
      exact hx ⟨z, hz⟩
  · intro hx
    cases k with
    | zero => exact Set.mem_univ _
    | succ k =>
      intro h
      exact (Nat.not_succ_le_self k) (hx.2 ((realizes_iff_range r (Nat.le_succ k) x).mpr h))

omit [CommRingObj (C := Type) (ZMod (p ^ n))] in
private theorem ideal_card (hp : p.Prime) (e : ℕ) (he : e ≤ n) :
    Nat.card (Ideal.span {(p : A) ^ e} : Type) = p ^ (n - e) := by
  let m := (p : A) ^ e
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h : (Ideal.span {m}).toAddSubgroup = AddSubgroup.zmultiples m := by
    apply le_antisymm
    · intro a ha
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(b.val : ℤ), ?_⟩
      rw [natCast_zsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm, ← hb]
    · apply AddSubgroup.zmultiples_le.mpr
      exact Ideal.subset_span (Set.mem_singleton m)
  change Nat.card (Ideal.span {m}).toAddSubgroup = _
  rw [h, Nat.card_congr (finEquivZMultiples (isOfFinAddOrder_of_finite m)).symm, Nat.card_fin]
  dsimp only [m]
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe _ (NeZero.ne _), Nat.gcd_eq_right (pow_dvd_pow p he)]
  calc
    p ^ n / p ^ e = (p ^ e * p ^ (n - e)) / p ^ e := by
      rw [← pow_add, Nat.add_sub_of_le he]
    _ = p ^ (n - e) := Nat.mul_div_cancel_left _ (pow_pos hp.pos _)

variable (hm : ∀ x y : ZMod (p ^ n), μ[ZMod (p ^ n)] (x, y) = x * y)
variable (hz : ∀ x : ZMod (p ^ n), (0 : ZMod (p ^ n) ⟶ ZMod (p ^ n)) x = 0)
variable (hp : p.Prime)

include hp in
private theorem wholeFinite (k r : ℕ) : Finite D[k,r] := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact Finite.of_injective _ (coords_injective k r)

include hm hz hp in
private theorem wholeCard (k r : ℕ) :
    Nat.card D[k,r] = (p ^ (n - n ⌈/⌉ (k + 1))) ^ r := by
  by_cases hn : n = 0
  · have hsub : Subsingleton A := by rw [hn, pow_zero]; infer_instance
    let : Subsingleton D[k,r] := (coords_injective k r).subsingleton
    obtain ⟨x, _⟩ := (exists_coord_primePower_iff hm hz hp (fun _ : Fin r ↦ (0 : A)) k).mpr
      (by omega)
    let : Nonempty D[k,r] := ⟨x⟩
    simp [Nat.card_unique, hn]
  · let e := n ⌈/⌉ (k + 1)
    let J := Ideal.span {(p : A) ^ e}
    have he : e ≤ n := (ceilDiv_le_iff_le_mul (Nat.succ_pos k)).mpr <| by
      have h : 1 * n ≤ (k + 1) * n := Nat.mul_le_mul_right n (Nat.succ_pos k)
      rw [Nat.one_mul] at h
      exact h
    let E := (primePowerTupleIdealIso hm hz hp (Nat.pos_of_ne_zero hn) k r).toEquiv.trans
      (Types.productIso (fun _ : Fin r ↦ (J : Type))).toEquiv
    rw [Nat.card_congr E, Nat.card_fun, Nat.card_fin, ideal_card hp e he]

include hm hz hp in
/-- The least-order-zero stratum consists of one point. -/
theorem card_leastOrderStratum_zero (r : ℕ) :
    Nat.card (leastOrderStratum (p := p) (n := n) 0 r) = 1 := by
  change Nat.card (↥(Set.univ : Set D[0,r])) = 1
  rw [Nat.card_congr (Equiv.Set.univ _), wholeCard hm hz hp]
  simp

include hm hz hp in
/-- The least-order-`k+1` stratum has the number of points at order `k+1` minus the number at
order `k`, given by the powers of the adjacent prime-power thresholds. -/
theorem card_leastOrderStratum_succ (k r : ℕ) :
    Nat.card (leastOrderStratum (p := p) (n := n) (k + 1) r) =
      (p ^ (n - n ⌈/⌉ (k + 2))) ^ r - (p ^ (n - n ⌈/⌉ (k + 1))) ^ r := by
  classical
  let := wholeFinite (n := n) hp (k + 1) r
  let S := Set.range (orderInclusion A r (Nat.le_succ k))
  have hcard : Nat.card S = Nat.card D[k,r] :=
    (Nat.card_congr (Equiv.ofInjective _ ((mono_iff_injective _).mp inferInstance))).symm
  have h : Nat.card S + Nat.card (↥(Sᶜ : Set D[k + 1,r])) = Nat.card D[k + 1,r] := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl S)
  rw [hcard, wholeCard hm hz hp k r, wholeCard hm hz hp (k + 1) r] at h
  change (p ^ (n - n ⌈/⌉ (k + 1))) ^ r + Nat.card (↥(Sᶜ : Set D[k + 1,r])) =
    (p ^ (n - n ⌈/⌉ (k + 2))) ^ r at h
  change Nat.card (↥(Sᶜ : Set D[k + 1,r])) = _
  omega

include hm hz hp in
/-- A successor stratum is empty exactly when the arity is zero or the two adjacent
thresholds coincide. This includes the trivial residue ring. -/
theorem isEmpty_leastOrderStratum_succ_iff (k r : ℕ) :
    IsEmpty (leastOrderStratum (p := p) (n := n) (k + 1) r) ↔
      r = 0 ∨ n ⌈/⌉ (k + 1) = n ⌈/⌉ (k + 2) := by
  by_cases hn : n = 0
  · let := wholeFinite (n := n) hp (k + 1) r
    have h : Nat.card (leastOrderStratum (p := p) (n := n) (k + 1) r) = 0 := by
      rw [card_leastOrderStratum_succ hm hz hp]
      simp [hn]
    refine ⟨fun _ ↦ Or.inr (by simp [hn]), fun _ ↦ ⟨fun x ↦ ?_⟩⟩
    let : Nonempty (leastOrderStratum (p := p) (n := n) (k + 1) r) := ⟨x⟩
    have hpos : 0 < Nat.card (leastOrderStratum (p := p) (n := n) (k + 1) r) := Nat.card_pos
    omega
  · let f := orderInclusion A r (Nat.le_succ k)
    have hi : IsIso f ↔ _ := isIso_orderInclusion_primePower_iff hm hz hp (Nat.pos_of_ne_zero hn)
      r (Nat.le_succ k)
    rw [← hi, isIso_iff_bijective]
    have hinj : Function.Injective f := (mono_iff_injective _).mp inferInstance
    constructor
    · intro h
      exact ⟨hinj, fun x ↦ by by_contra hx; exact h.false ⟨x, hx⟩⟩
    · intro h
      exact ⟨fun x ↦ x.property (h.2 x.val)⟩

end CategoryTheory.higherInfinitesimalsTuple
