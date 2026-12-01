/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ReducedUnicellularHypermonopoles
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.Polynomial.Pochhammer
import MathlibExt.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesGenusBounds
import MathlibExt.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesVanishing
import MathlibExt.Combinatorics.Enumerative.Stirling
import MathlibExt.Combinatorics.Enumerative.UnicellularHypermonopolesFinRotate

/-!
# Counting reduced unicellular hypermonopoles with a cyclic vertex permutation

This module proves the inclusion-exclusion formula for the number of reduced unicellular
hypermonopoles with a cyclic vertex permutation, expressing the count `r(n, k)` as an
alternating sum of cyclic product numbers `H`.

## References

* Robert Cori and Gábor Hetyei, *On Reduced Unicellular Hypermonopoles*, Journal of Integer
  Sequences 28 (2025), Article 25.3.3 (arXiv:2403.19569), Proposition 12.
-/

namespace MetaMathlibExt

namespace card_reduced_unicellular_hypermonopoles_finRotate

private theorem cycleCount_conj {α : Type*} [Fintype α] [DecidableEq α]
    (g σ : Equiv.Perm α) :
    cycleQuotientCount (g * σ * g⁻¹) = cycleQuotientCount σ := by
  rw [cycleQuotientCount_eq, cycleQuotientCount_eq, Equiv.Perm.cycleType_conj]
  congr 1
  refine Fintype.card_congr
    { toFun := fun y ↦ ⟨g⁻¹ y.1, ?_⟩
      invFun := fun x ↦ ⟨g x.1, ?_⟩
      left_inv := fun y ↦ by ext; simp
      right_inv := fun x ↦ by ext; simp }
  · have h : (g * σ * g⁻¹) y.1 = y.1 := y.2
    change σ (g⁻¹ y.1) = g⁻¹ y.1
    simp only [Equiv.Perm.mul_apply] at h
    have h2 := congrArg (fun z ↦ g⁻¹ z) h
    simpa using h2
  · have h : σ x.1 = x.1 := x.2
    change (g * σ * g⁻¹) (g x.1) = g x.1
    simp [Equiv.Perm.mul_apply, h]

private theorem fixed_card_le_cycleCount {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    Fintype.card (Function.fixedPoints σ) ≤ cycleQuotientCount σ := by
  rw [cycleQuotientCount_eq]
  omega

private theorem cycleCount_eq_card_of_forall_fixed {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Equiv.Perm α) (h : ∀ x, σ x = x) :
    cycleQuotientCount σ = Fintype.card α := by
  have hsum : σ.cycleType.sum = 0 := by
    rw [Equiv.Perm.sum_cycleType, Finset.card_eq_zero]
    ext x
    simp [Equiv.Perm.mem_support, h]
  have hcard : σ.cycleType.card = 0 := by
    have hle := Multiset.card_nsmul_le_sum
      (fun _ hm ↦ Equiv.Perm.two_le_of_mem_cycleType hm : ∀ m ∈ σ.cycleType, 2 ≤ m)
    rw [hsum] at hle
    simp only [nsmul_eq_mul, Nat.cast_id] at hle
    omega
  rw [cycleQuotientCount_eq, hcard, Nat.zero_add]
  refine Fintype.card_congr
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, h x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem cycleCount_finRotate {n : ℕ} (hn : 2 ≤ n) :
    cycleQuotientCount (finRotate n) = 1 := by
  rw [cycleQuotientCount_eq, Equiv.Perm.card_fixedPoints, Fintype.card_fin,
    cycleType_finRotate_of_le hn]
  simp

private theorem cycleCount_eq_one_of_forall_sameCycle {α : Type*} [Fintype α]
    (σ : Equiv.Perm α) (x₀ : α) (h : ∀ x, σ.SameCycle x x₀) :
    cycleQuotientCount σ = 1 := by
  rw [cycleQuotientCount]
  exact @Nat.card_unique _ ⟨Quotient.mk _ x₀⟩
    ⟨fun a b ↦ Quotient.inductionOn₂ a b
      (fun x y ↦ Quotient.sound ((h x).trans (h y).symm))⟩

private theorem cycleType_eq_of_cycleCount_eq_one {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Equiv.Perm α) (m : ℕ) (hm : Fintype.card α = m)
    (hm2 : 2 ≤ m) (hσ : cycleQuotientCount σ = 1) : σ.cycleType = {m} := by
  rw [cycleQuotientCount_eq, Equiv.Perm.card_fixedPoints, hm] at hσ
  have hle : σ.cycleType.sum ≤ m := by
    calc σ.cycleType.sum ≤ Fintype.card α := σ.sum_cycleType_le
      _ = m := hm
  have hcard : σ.cycleType.card = 1 := by
    rcases Nat.eq_zero_or_pos σ.cycleType.card with h0 | hpos
    · have hsum0 : σ.cycleType.sum = 0 := by
        rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero]
      omega
    · omega
  obtain ⟨r, hr⟩ := Multiset.card_eq_one.mp hcard
  rw [hr, Multiset.sum_singleton] at hle hσ
  rw [Multiset.card_singleton] at hσ
  have hrval : r = m := by omega
  rw [hr, hrval]

private theorem mem_inf_finset {ι α : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] (s : Finset ι) (f : ι → Finset α) (a : α) :
    a ∈ s.inf f ↔ ∀ i ∈ s, a ∈ f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ ha ih =>
      rw [← Finset.cons_eq_insert _ _ ha, Finset.inf_cons]
      simp [Finset.mem_inter, ih]

private theorem sameCycle_of_cycleCount_eq_one {α : Type*} [Fintype α]
    (σ : Equiv.Perm α) (hσ : cycleQuotientCount σ = 1) (a b : α) :
    σ.SameCycle a b := by
  rw [cycleQuotientCount, Nat.card_eq_one_iff_exists] at hσ
  obtain ⟨q, hq⟩ := hσ
  have heq : (Quotient.mk _ a : Quotient (Equiv.Perm.SameCycle.setoid σ)) =
      Quotient.mk _ b := (hq _).trans (hq _).symm
  exact Quotient.exact heq

/-- Powers of a permutation agree with iteration of its underlying function. -/
private theorem perm_pow_apply_iterate {T : Type*} (g : Equiv.Perm T) (t : T) (r : ℕ) :
    (g ^ r) t = (⇑g)^[r] t := by
  induction r with
  | zero => simp
  | succ r ih =>
      have h1 : (g ^ (r + 1)) t = g ((g ^ r) t) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      have h2 : (⇑g)^[r + 1] t = g ((⇑g)^[r] t) := by
        rw [← Nat.succ_eq_add_one, Function.iterate_succ_apply']
      rw [h1, ih, ← h2]

/-- Reaching a target by iterating first-hit maps: if each `φ`-step follows `τ`-iterates
until first landing outside `S`, then `τ`-reachability implies `φ`-reachability. -/
private theorem reach_of_iterate {X T : Type*} (τ : Equiv.Perm X) (φ : T → T)
    (val : T → X) (S : Finset X) {t₀ : T} (ht₀ : val t₀ ∉ S)
    (hφ : ∀ t, ∃ ℓ, 1 ≤ ℓ ∧ (τ ^ ℓ) (val t) = val (φ t) ∧
      ∀ j, 1 ≤ j → j < ℓ → (τ ^ j) (val t) ∈ S) :
    ∀ (t : T) (m : ℕ), 1 ≤ m → (τ ^ m) (val t) = val t₀ →
      ∃ r, val (φ^[r] t) = val t₀ := by
  suffices key : ∀ m t, 1 ≤ m → (τ ^ m) (val t) = val t₀ →
      ∃ r, val (φ^[r] t) = val t₀ from fun t m hm1 hm ↦ key m t hm1 hm
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih t hm1 hm
  obtain ⟨ℓ, hℓ1, hℓeq, hℓmin⟩ := hφ t
  have hℓm : ℓ ≤ m := by
    by_contra hcon
    have hlt : m < ℓ := not_le.mp hcon
    have hmem := hℓmin m hm1 hlt
    rw [hm] at hmem
    exact absurd hmem ht₀
  have hsplit : m - ℓ + ℓ = m := Nat.sub_add_cancel hℓm
  have hrem : (τ ^ (m - ℓ)) (val (φ t)) = val t₀ := by
    have hcalc : (τ ^ (m - ℓ)) ((τ ^ ℓ) (val t)) = val t₀ := by
      have hpow : (τ ^ (m - ℓ)) ((τ ^ ℓ) (val t)) = (τ ^ (m - ℓ + ℓ)) (val t) := by
        rw [pow_add, Equiv.Perm.mul_apply]
      rw [hpow, hsplit, hm]
    rwa [hℓeq] at hcalc
  by_cases hml : m - ℓ = 0
  · refine ⟨1, ?_⟩
    rw [hml, pow_zero] at hrem
    exact hrem
  · have hpos : 1 ≤ m - ℓ := Nat.one_le_iff_ne_zero.mpr hml
    have hlt : m - ℓ < m := by omega
    obtain ⟨r, hr⟩ := ih (m - ℓ) hlt (φ t) hpos hrem
    refine ⟨r + 1, ?_⟩
    rw [← Nat.succ_eq_add_one, Function.iterate_succ_apply]
    exact hr

/-- Removing a set of points from a single cycle leaves a single cycle on the rest:
the "next point outside `S`" map is a permutation with one cycle. -/
private theorem skipCycle {X : Type*} [Fintype X] [DecidableEq X] (τ : Equiv.Perm X)
    (hτ : cycleQuotientCount τ = 1) (S : Finset X) (t₀ : {t : X // t ∉ S}) :
    ∃ τ' : Equiv.Perm {t : X // t ∉ S},
      (∀ t : {t : X // t ∉ S}, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ (τ ^ ℓ) t.1 = (τ' t).1 ∧
        ∀ j : ℕ, 1 ≤ j → j < ℓ → (τ ^ j) t.1 ∈ S) ∧
      cycleQuotientCount τ' = 1 := by
  classical
  have hex : ∀ t : {t : X // t ∉ S}, ∃ m : ℕ, 1 ≤ m ∧ (τ ^ m) t.1 ∉ S := by
    intro t
    refine ⟨orderOf τ, orderOf_pos τ, ?_⟩
    rw [pow_orderOf_eq_one]
    exact t.2
  set φ : {t : X // t ∉ S} → {t : X // t ∉ S} :=
    fun t ↦ ⟨(τ ^ Nat.find (hex t)) t.1, (Nat.find_spec (hex t)).2⟩
  have hfind1 : ∀ t, 1 ≤ Nat.find (hex t) := fun t ↦ (Nat.find_spec (hex t)).1
  have hmin : ∀ (t : {t : X // t ∉ S}) (j : ℕ), 1 ≤ j → j < Nat.find (hex t) →
      (τ ^ j) t.1 ∈ S := by
    intro t j hj1 hjlt
    by_contra hmem
    have hle := Nat.find_min' (hex t) ⟨hj1, hmem⟩
    omega
  have core : ∀ (u v : {t : X // t ∉ S}) (c d : ℕ), 1 ≤ c →
      (τ ^ c) u.1 = (τ ^ d) v.1 → c ≤ d →
      (∀ j, 1 ≤ j → j < d → (τ ^ j) v.1 ∈ S) → u = v := by
    intro u v c d hc1 h hle hlt'
    have hba : c + (d - c) = d := Nat.add_sub_of_le hle
    have hpow : (τ ^ d) v.1 = (τ ^ c) ((τ ^ (d - c)) v.1) := by
      have hstep : (τ ^ (c + (d - c))) v.1 = (τ ^ c) ((τ ^ (d - c)) v.1) := by
        rw [pow_add, Equiv.Perm.mul_apply]
      rwa [hba] at hstep
    rw [← h] at hpow
    have huv : u.1 = (τ ^ (d - c)) v.1 := (τ ^ c).injective hpow
    by_cases heq : c = d
    · subst heq
      rw [Nat.sub_self, pow_zero] at huv
      exact Subtype.ext huv
    · have hlt1 : 1 ≤ d - c := by omega
      have hlt2 : d - c < d := by omega
      have hmem := hlt' (d - c) hlt1 hlt2
      rw [← huv] at hmem
      exact absurd hmem u.2
  have hinj : Function.Injective φ := by
    intro t₁ t₂ h
    have hval : (τ ^ Nat.find (hex t₁)) t₁.1 = (τ ^ Nat.find (hex t₂)) t₂.1 :=
      congrArg Subtype.val h
    rcases le_total (Nat.find (hex t₁)) (Nat.find (hex t₂)) with hab | hab
    · exact core t₁ t₂ _ _ (hfind1 t₁) hval hab (hmin t₂)
    · exact (core t₂ t₁ _ _ (hfind1 t₂) hval.symm hab (hmin t₁)).symm
  have hbij : Function.Bijective φ := Finite.injective_iff_bijective.mp hinj
  set τ' : Equiv.Perm {t : X // t ∉ S} := Equiv.ofBijective φ hbij
  have hchar : ∀ t : {t : X // t ∉ S}, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ (τ ^ ℓ) t.1 = (τ' t).1 ∧
      ∀ j : ℕ, 1 ≤ j → j < ℓ → (τ ^ j) t.1 ∈ S := by
    intro t
    exact ⟨Nat.find (hex t), hfind1 t, rfl, hmin t⟩
  have hcount : cycleQuotientCount τ' = 1 := by
    refine cycleCount_eq_one_of_forall_sameCycle τ' t₀ fun t ↦ ?_
    have hsame := sameCycle_of_cycleCount_eq_one τ hτ t.1 t₀.1
    obtain ⟨m, hm⟩ := hsame.exists_nat_pow_eq
    by_cases hm0 : m = 0
    · subst hm0
      have hval : t.1 = t₀.1 := hm
      have hteq : t = t₀ := Subtype.ext hval
      subst hteq
      exact Equiv.Perm.SameCycle.rfl
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      obtain ⟨r, hr⟩ :=
        reach_of_iterate τ φ Subtype.val S t₀.2
          (fun t ↦ ⟨Nat.find (hex t), hfind1 t, rfl, hmin t⟩) t m hm1 hm
      have hL1 := perm_pow_apply_iterate τ' t r
      have hval : ((τ' ^ r) t).1 = t₀.1 := by
        rw [hL1]
        exact hr
      have hteq : (τ' ^ r) t = t₀ := Subtype.ext hval
      exact ⟨(r : ℤ), by rw [zpow_natCast]; exact hteq⟩
  exact ⟨τ', hchar, hcount⟩

/-- Restricting a permutation fixing `S` pointwise to the complement of `S`. -/
private theorem restrictPerm {X : Type*} [Fintype X] [DecidableEq X] (α : Equiv.Perm X)
    (S : Finset X) (hα : ∀ s ∈ S, α s = s) :
    ∃ α' : Equiv.Perm {t : X // t ∉ S}, (∀ t, (α' t).1 = α t.1) ∧
      (∀ t, ((α'⁻¹) t).1 = α⁻¹ t.1) := by
  have hinv : ∀ s ∈ S, α⁻¹ s = s := by
    intro s hs
    have h : α.symm (α s) = α.symm s := congrArg (fun x ↦ α.symm x) (hα s hs)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  have hmem1 : ∀ t : {t : X // t ∉ S}, α t.1 ∉ S := by
    intro t hmem
    have h2 : t.1 = α⁻¹ (α t.1) := (Equiv.symm_apply_apply α t.1).symm
    have ht2 := t.2
    rw [h2, hinv _ hmem] at ht2
    exact ht2 hmem
  have hmem2 : ∀ t : {t : X // t ∉ S}, α⁻¹ t.1 ∉ S := by
    intro t hmem
    have h2 : t.1 = α (α⁻¹ t.1) := (Equiv.apply_symm_apply α t.1).symm
    have ht2 := t.2
    rw [h2, hα _ hmem] at ht2
    exact ht2 hmem
  let e : Equiv.Perm {t : X // t ∉ S} :=
    { toFun := fun t ↦ ⟨α t.1, hmem1 t⟩
      invFun := fun t ↦ ⟨α⁻¹ t.1, hmem2 t⟩
      left_inv := fun t ↦ by simp
      right_inv := fun t ↦ by simp }
  exact ⟨e, fun t ↦ rfl, fun t ↦ rfl⟩

/-- Extending a permutation of the complement of `S` by the identity on `S`. -/
private theorem extendPerm {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset X) (α' : Equiv.Perm {t : X // t ∉ S}) :
    ∃ α : Equiv.Perm X, (∀ s ∈ S, α s = s) ∧
      (∀ t : {t : X // t ∉ S}, α t.1 = (α' t).1) ∧
      (∀ t : {t : X // t ∉ S}, α⁻¹ t.1 = ((α'⁻¹) t).1) := by
  classical
  have hleft : ∀ x : X, (fun x ↦ if h : x ∉ S then (((α'⁻¹) ⟨x, h⟩).1) else x)
      ((fun x ↦ if h : x ∉ S then (α' ⟨x, h⟩).1 else x) x) = x := by
    intro x
    dsimp only
    by_cases hx : x ∉ S
    · rw [dite_eq_left hx]
      have hmem : (α' ⟨x, hx⟩).1 ∉ S := (α' ⟨x, hx⟩).2
      rw [dite_eq_left hmem]
      have hback : ((α'⁻¹) (α' ⟨x, hx⟩)).1 = x :=
        congrArg Subtype.val (Equiv.symm_apply_apply α' ⟨x, hx⟩)
      have harg : (⟨(α' ⟨x, hx⟩).1, hmem⟩ : {t : X // t ∉ S}) = α' ⟨x, hx⟩ :=
        Subtype.ext rfl
      rw [harg]
      exact hback
    · rw [dite_eq_right hx, dite_eq_right hx]
  have hright : ∀ x : X, (fun x ↦ if h : x ∉ S then (α' ⟨x, h⟩).1 else x)
      ((fun x ↦ if h : x ∉ S then (((α'⁻¹) ⟨x, h⟩).1) else x) x) = x := by
    intro x
    dsimp only
    by_cases hx : x ∉ S
    · rw [dite_eq_left hx]
      have hmem : (((α'⁻¹) ⟨x, hx⟩).1) ∉ S := ((α'⁻¹) ⟨x, hx⟩).2
      rw [dite_eq_left hmem]
      have hback : (α' ((α'⁻¹) ⟨x, hx⟩)).1 = x :=
        congrArg Subtype.val (Equiv.apply_symm_apply α' ⟨x, hx⟩)
      have harg : (⟨((α'⁻¹) ⟨x, hx⟩).1, hmem⟩ : {t : X // t ∉ S}) =
          (α'⁻¹) ⟨x, hx⟩ := Subtype.ext rfl
      rw [harg]
      exact hback
    · rw [dite_eq_right hx, dite_eq_right hx]
  let e : Equiv.Perm X :=
    { toFun := fun x ↦ if h : x ∉ S then (α' ⟨x, h⟩).1 else x
      invFun := fun x ↦ if h : x ∉ S then (((α'⁻¹) ⟨x, h⟩).1) else x
      left_inv := hleft
      right_inv := hright }
  refine ⟨e, ?_, ?_, ?_⟩
  · intro s hs
    change (if h : s ∉ S then (α' ⟨s, h⟩).1 else s) = s
    rw [dite_eq_right (fun h ↦ h hs)]
  · intro t
    change (if h : t.1 ∉ S then (α' ⟨t.1, h⟩).1 else t.1) = (α' t).1
    rw [dite_eq_left t.2]
  · intro t
    change (if h : t.1 ∉ S then (((α'⁻¹) ⟨t.1, h⟩).1) else t.1) = ((α'⁻¹) t).1
    rw [dite_eq_left t.2]

/-- The cycles of a permutation fixing `S` are those of its restriction plus one per point
of `S`: each fixed point is its own cycle and the other cycles lie in the complement. -/
private theorem cycleCount_restrict {X : Type*} [Fintype X] [DecidableEq X]
    (α : Equiv.Perm X) (S : Finset X) (hα : ∀ s ∈ S, α s = s)
    (α' : Equiv.Perm {t : X // t ∉ S})
    (hres : ∀ t : {t : X // t ∉ S}, (α' t).1 = α t.1) :
    cycleQuotientCount α = cycleQuotientCount α' + S.card := by
  classical
  have hpow : ∀ m : ℕ, ∀ t : {t : X // t ∉ S}, ((α' ^ m) t).1 = (α ^ m) t.1 := by
    intro m t
    induction m with
    | zero => rfl
    | succ m ih =>
        have h1 : ((α' ^ (m + 1)) t).1 = (α' ((α' ^ m) t)).1 := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        have h2 : ((α ^ (m + 1)) t.1) = α ((α ^ m) t.1) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [h1, h2, hres, ih]
  let toCycle : X → Quotient (Equiv.Perm.SameCycle.setoid α') ⊕ {s : X // s ∈ S} :=
    fun x ↦ if hx : x ∈ S then Sum.inr ⟨x, hx⟩
      else Sum.inl (Quotient.mk _ ⟨x, hx⟩)
  have htc_in : ∀ (x : X) (hx : x ∈ S), toCycle x = Sum.inr ⟨x, hx⟩ :=
    fun x hx ↦ dite_eq_left hx
  have htc_out : ∀ (x : X) (hx : x ∉ S),
      toCycle x = Sum.inl (Quotient.mk _ ⟨x, hx⟩) := fun x hx ↦ dite_eq_right hx
  have toCycle_eq : ∀ x y : X, α.SameCycle x y → toCycle x = toCycle y := by
    intro x y hxy
    by_cases hx : x ∈ S
    · have hxy' : x = y := hxy.eq_of_left (hα x hx)
      subst hxy'
      rfl
    · have hy : y ∉ S := by
        intro hyS
        have hxy' : x = y := hxy.eq_of_right (hα y hyS)
        rw [hxy'] at hx
        exact hx hyS
      rw [htc_out x hx, htc_out y hy]
      congr 1
      apply Quotient.sound
      obtain ⟨m, hm⟩ := hxy.exists_nat_pow_eq
      refine ⟨(m : ℤ), ?_⟩
      rw [zpow_natCast]
      apply Subtype.ext
      rw [hpow m ⟨x, hx⟩]
      exact hm
  have e : Quotient (Equiv.Perm.SameCycle.setoid α) ≃
      Quotient (Equiv.Perm.SameCycle.setoid α') ⊕ {s : X // s ∈ S} := by
    refine Equiv.ofBijective (Quotient.lift toCycle toCycle_eq) ?_
    constructor
    · intro a b hab
      refine Quotient.inductionOn₂ a b ?_ hab
      intro x y hxy
      rw [Quotient.lift_mk, Quotient.lift_mk] at hxy
      apply Quotient.sound
      by_cases hx : x ∈ S
      · by_cases hy : y ∈ S
        · rw [htc_in x hx, htc_in y hy] at hxy
          have hval : x = y := by simpa using hxy
          subst hval
          exact Equiv.Perm.SameCycle.rfl
        · rw [htc_in x hx, htc_out y hy] at hxy
          exact (Sum.inl_ne_inr hxy.symm).elim
      · by_cases hy : y ∈ S
        · rw [htc_out x hx, htc_in y hy] at hxy
          exact (Sum.inl_ne_inr hxy).elim
        · rw [htc_out x hx, htc_out y hy] at hxy
          have hquot : (Quotient.mk _ ⟨x, hx⟩ :
              Quotient (Equiv.Perm.SameCycle.setoid α')) =
              Quotient.mk _ ⟨y, hy⟩ := by simpa using hxy
          have hsame := Quotient.exact hquot
          obtain ⟨m, hm⟩ := hsame.exists_nat_pow_eq
          refine ⟨(m : ℤ), ?_⟩
          rw [zpow_natCast]
          have hval := congrArg Subtype.val hm
          rw [hpow m ⟨x, hx⟩] at hval
          exact hval
    · rintro (q | s)
      · refine Quotient.inductionOn q ?_
        intro t
        refine ⟨Quotient.mk _ t.1, ?_⟩
        rw [Quotient.lift_mk, htc_out t.1 t.2]
      · refine ⟨Quotient.mk _ s.1, ?_⟩
        rw [Quotient.lift_mk, htc_in s.1 s.2]
  have hcardS : Nat.card {s : X // s ∈ S} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilter : Finset.univ.filter (fun x ↦ x ∈ S) = S := by
      ext x
      simp
    rw [hfilter]
  rw [cycleQuotientCount, Nat.card_congr e, Nat.card_sum, ← cycleQuotientCount, hcardS]

/-- A permutation fixing `S` pointwise has its inverse fixing `S` too. -/
private theorem inv_fix_of_fix {X : Type*} (α : Equiv.Perm X) (S : Finset X)
    (hα : ∀ s ∈ S, α s = s) : ∀ s ∈ S, α⁻¹ s = s := by
  intro s hs
  have h : α.symm (α s) = α.symm s := congrArg (fun x ↦ α.symm x) (hα s hs)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- Below the first hitting time of the complement of `S`, the face `α⁻¹ * σ` follows `σ`. -/
private theorem face_pow_eq_sigma_pow {X : Type*} [Fintype X] [DecidableEq X]
    (α σ : Equiv.Perm X) (S : Finset X) (hinv : ∀ s ∈ S, α⁻¹ s = s) :
    ∀ (x : X) (ℓ : ℕ), (∀ r, 1 ≤ r → r < ℓ → (σ ^ r) x ∈ S) →
      ∀ r < ℓ, (((α⁻¹ * σ) ^ r) x) = ((σ ^ r) x) := by
  intro x ℓ hmin
  have key : ∀ r, r < ℓ → (((α⁻¹ * σ) ^ r) x) = ((σ ^ r) x) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
        intro hr
        have h1 : ((((α⁻¹ * σ) ^ (r + 1))) x) =
            (α⁻¹ * σ) ((((α⁻¹ * σ) ^ r)) x) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        have h2 : ((σ ^ (r + 1)) x) = σ ((σ ^ r) x) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        have hr' : r < ℓ := by omega
        rw [h1, ih hr', Equiv.Perm.mul_apply]
        have hmem : σ ((σ ^ r) x) ∈ S := by
          rw [← h2]
          exact hmin (r + 1) (by omega) (by omega)
        rw [hinv _ hmem, h2]
  exact fun r hr ↦ key r hr

/-- At the first hitting time, the face lands where `α⁻¹` sends the `σ`-iterate. -/
private theorem face_pow_eq_inv {X : Type*} [Fintype X] [DecidableEq X]
    (α σ : Equiv.Perm X) (S : Finset X) (hinv : ∀ s ∈ S, α⁻¹ s = s) :
    ∀ (x : X) (ℓ : ℕ), 1 ≤ ℓ → (∀ r, 1 ≤ r → r < ℓ → (σ ^ r) x ∈ S) →
      (((α⁻¹ * σ) ^ ℓ) x) = α⁻¹ ((σ ^ ℓ) x) := by
  intro x ℓ hℓ1 hmin
  have hsub : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ1
  have e1 : ((((α⁻¹ * σ) ^ (ℓ - 1 + 1))) x) =
      (α⁻¹ * σ) ((((α⁻¹ * σ) ^ (ℓ - 1))) x) := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have e2 : ((σ ^ (ℓ - 1 + 1)) x) = σ ((σ ^ (ℓ - 1)) x) := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hH1 : ((((α⁻¹ * σ) ^ (ℓ - 1))) x) = ((σ ^ (ℓ - 1)) x) :=
    face_pow_eq_sigma_pow α σ S hinv x ℓ hmin (ℓ - 1) (by omega)
  calc (((α⁻¹ * σ) ^ ℓ) x) = ((((α⁻¹ * σ) ^ (ℓ - 1 + 1))) x) := by rw [hsub]
    _ = (α⁻¹ * σ) ((((α⁻¹ * σ) ^ (ℓ - 1))) x) := e1
    _ = (α⁻¹ * σ) (((σ ^ (ℓ - 1))) x) := by rw [hH1]
    _ = α⁻¹ (σ (((σ ^ (ℓ - 1))) x)) := by rw [Equiv.Perm.mul_apply]
    _ = α⁻¹ (((σ ^ (ℓ - 1 + 1))) x) := by rw [e2]
    _ = α⁻¹ (((σ ^ ℓ)) x) := by rw [hsub]

/-- Each step of the small face follows the big face until first leaving `S`. -/
private theorem face_step {X : Type*} [Fintype X] [DecidableEq X]
    (α σ : Equiv.Perm X) (S : Finset X) (hinv : ∀ s ∈ S, α⁻¹ s = s)
    (α' : Equiv.Perm {t : X // t ∉ S}) (σ' : Equiv.Perm {t : X // t ∉ S})
    (hα2 : ∀ t : {t : X // t ∉ S}, ((α'⁻¹) t).1 = α⁻¹ t.1)
    (hσ' : ∀ t : {t : X // t ∉ S}, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ (σ ^ ℓ) t.1 = (σ' t).1 ∧
      ∀ j : ℕ, 1 ≤ j → j < ℓ → (σ ^ j) t.1 ∈ S) :
    ∀ t : {t : X // t ∉ S}, ∃ ℓ : ℕ, 1 ≤ ℓ ∧
      ((((α⁻¹ * σ) ^ ℓ)) t.1) = ((((α'⁻¹) * σ') t).1) ∧
      ∀ j : ℕ, 1 ≤ j → j < ℓ → ((((α⁻¹ * σ) ^ j)) t.1) ∈ S := by
  intro t
  obtain ⟨ℓ, hℓ1, hℓeq, hℓmin⟩ := hσ' t
  refine ⟨ℓ, hℓ1, ?_, ?_⟩
  · have hgen := face_pow_eq_inv α σ S hinv t.1 ℓ hℓ1 hℓmin
    rw [hgen, hℓeq, ← hα2, Equiv.Perm.mul_apply]
  · intro j hj1 hjlt
    have hH1 := face_pow_eq_sigma_pow α σ S hinv t.1 ℓ hℓmin j hjlt
    rw [hH1]
    exact hℓmin j hj1 hjlt

/-- Cycles of the small face lift to cycles of the big face. -/
private theorem face_sameCycle_of_small {X : Type*} [Fintype X] [DecidableEq X]
    (α σ : Equiv.Perm X) (S : Finset X) (hinv : ∀ s ∈ S, α⁻¹ s = s)
    (α' : Equiv.Perm {t : X // t ∉ S}) (σ' : Equiv.Perm {t : X // t ∉ S})
    (hα2 : ∀ t : {t : X // t ∉ S}, ((α'⁻¹) t).1 = α⁻¹ t.1)
    (hσ' : ∀ t : {t : X // t ∉ S}, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ (σ ^ ℓ) t.1 = (σ' t).1 ∧
      ∀ j : ℕ, 1 ≤ j → j < ℓ → (σ ^ j) t.1 ∈ S) :
    ∀ a b : {t : X // t ∉ S}, ((α'⁻¹) * σ').SameCycle a b →
      (α⁻¹ * σ).SameCycle a.1 b.1 := by
  have hφπ := face_step α σ S hinv α' σ' hα2 hσ'
  have hpos : ∀ (a : {t : X // t ∉ S}) (m : ℕ) (b : {t : X // t ∉ S}),
      ((((α'⁻¹) * σ') ^ m) a) = b → (α⁻¹ * σ).SameCycle a.1 b.1 := by
    intro a m
    induction m generalizing a with
    | zero =>
        intro b hb
        have hab : a = b := hb
        subst hab
        exact Equiv.Perm.SameCycle.rfl
    | succ m ih =>
        intro b hb
        have hstep : ((((α'⁻¹) * σ') ^ (m + 1)) a) =
            ((α'⁻¹) * σ') ((((α'⁻¹) * σ') ^ m) a) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hstep] at hb
        have hIH := ih a ((((α'⁻¹) * σ') ^ m) a) rfl
        obtain ⟨ℓ, -, hℓeq, -⟩ := hφπ ((((α'⁻¹) * σ') ^ m) a)
        have hlast : (α⁻¹ * σ).SameCycle ((((α'⁻¹) * σ') ^ m) a).1 b.1 :=
          ⟨(ℓ : ℤ), by
            rw [zpow_natCast, hℓeq]
            exact congrArg Subtype.val hb⟩
        exact hIH.trans hlast
  intro a b hsame
  obtain ⟨c, hc⟩ := hsame
  by_cases hc0 : 0 ≤ c
  · have hm : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg hc0
    rw [← hm] at hc
    rw [zpow_natCast] at hc
    exact hpos a c.toNat b hc
  · have hneg : 0 ≤ -c := by omega
    have hm : (((-c).toNat : ℕ) : ℤ) = -c := Int.toNat_of_nonneg hneg
    have hcomp : ((((α'⁻¹) * σ') ^ (-c)) ((((α'⁻¹) * σ') ^ c) a)) = a := by
      rw [show ((((α'⁻¹) * σ') ^ (-c)) ((((α'⁻¹) * σ') ^ c) a)) =
          ((((α'⁻¹) * σ') ^ (-c) * ((α'⁻¹) * σ') ^ c)) a from
        (Equiv.Perm.mul_apply _ _ _).symm, ← zpow_add, neg_add_cancel, zpow_zero]
      rfl
    rw [hc] at hcomp
    rw [← hm] at hcomp
    rw [zpow_natCast] at hcomp
    have hpos' := hpos b (-c).toNat a hcomp
    exact hpos'.symm

/-- The face is a single cycle before removing points if and only if it is after. -/
private theorem face_count_iff {X : Type*} [Fintype X] [DecidableEq X]
    (α σ : Equiv.Perm X) (S : Finset X) (hα : ∀ s ∈ S, α s = s)
    (α' : Equiv.Perm {t : X // t ∉ S}) (σ' : Equiv.Perm {t : X // t ∉ S})
    (hα2 : ∀ t : {t : X // t ∉ S}, ((α'⁻¹) t).1 = α⁻¹ t.1)
    (hσ' : ∀ t : {t : X // t ∉ S}, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ (σ ^ ℓ) t.1 = (σ' t).1 ∧
      ∀ j : ℕ, 1 ≤ j → j < ℓ → (σ ^ j) t.1 ∈ S)
    (t₀ : {t : X // t ∉ S}) (hσ1 : cycleQuotientCount σ = 1) :
    cycleQuotientCount (α⁻¹ * σ) = 1 ↔
      cycleQuotientCount ((α'⁻¹) * σ') = 1 := by
  classical
  have hinv := inv_fix_of_fix α S hα
  have hφπ := face_step α σ S hinv α' σ' hα2 hσ'
  have hlift := face_sameCycle_of_small α σ S hinv α' σ' hα2 hσ'
  constructor
  · intro hπ
    refine cycleCount_eq_one_of_forall_sameCycle _ t₀ fun t ↦ ?_
    have hsame := sameCycle_of_cycleCount_eq_one _ hπ t.1 t₀.1
    obtain ⟨m, hm⟩ := hsame.exists_nat_pow_eq
    by_cases hm0 : m = 0
    · subst hm0
      have hval : t.1 = t₀.1 := hm
      have hteq : t = t₀ := Subtype.ext hval
      subst hteq
      exact Equiv.Perm.SameCycle.rfl
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      obtain ⟨r, hr⟩ :=
        reach_of_iterate (α⁻¹ * σ) (⇑((α'⁻¹) * σ')) Subtype.val S t₀.2 hφπ t m
          hm1 hm
      have hL1 := perm_pow_apply_iterate ((α'⁻¹) * σ') t r
      have hval : ((((α'⁻¹) * σ') ^ r) t).1 = t₀.1 := by
        rw [hL1]
        exact hr
      have hteq : ((((α'⁻¹) * σ') ^ r) t) = t₀ := Subtype.ext hval
      exact ⟨(r : ℤ), by rw [zpow_natCast]; exact hteq⟩
  · intro hπ'
    have hinvT : ∀ x : X, x ∉ S → α⁻¹ x ∉ S := by
      intro x hx hcon
      have h2 : x = α (α⁻¹ x) := (Equiv.apply_symm_apply α x).symm
      rw [h2, hα _ hcon] at hx
      exact hx hcon
    refine cycleCount_eq_one_of_forall_sameCycle _ t₀.1 fun x ↦ ?_
    by_cases hx : x ∈ S
    · have hsameσ := sameCycle_of_cycleCount_eq_one _ hσ1 x t₀.1
      obtain ⟨m, hm⟩ := hsameσ.exists_nat_pow_eq
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · have hx0 : x = t₀.1 := hm
          rw [hx0] at hx
          exact absurd hx t₀.2
        · exact hpos
      have hexσ : ∃ ℓ, 1 ≤ ℓ ∧ (σ ^ ℓ) x ∉ S := ⟨m, hm1, by rw [hm]; exact t₀.2⟩
      set ℓ := Nat.find hexσ with hℓdef
      have hℓ1 : 1 ≤ ℓ := (Nat.find_spec hexσ).1
      have hℓmem : (σ ^ ℓ) x ∉ S := (Nat.find_spec hexσ).2
      have hℓmin : ∀ r, 1 ≤ r → r < ℓ → (σ ^ r) x ∈ S := by
        intro r hr1 hrlt
        by_contra hcon
        have hle := Nat.find_min' hexσ ⟨hr1, hcon⟩
        omega
      have hgen := face_pow_eq_inv α σ S hinv x ℓ hℓ1 hℓmin
      have hyT : ((((α⁻¹ * σ)) ^ ℓ) x) ∉ S := by
        rw [hgen]
        exact hinvT _ hℓmem
      have hreach : (α⁻¹ * σ).SameCycle x ((((α⁻¹ * σ)) ^ ℓ) x) :=
        ⟨(ℓ : ℤ), by rw [zpow_natCast]⟩
      have hsame' := sameCycle_of_cycleCount_eq_one _ hπ'
        ⟨(((α⁻¹ * σ)) ^ ℓ) x, hyT⟩ t₀
      have htrans := hlift _ _ hsame'
      exact hreach.trans htrans
    · have hsame' := sameCycle_of_cycleCount_eq_one _ hπ' ⟨x, hx⟩ t₀
      exact hlift _ _ hsame'

/-- Cycle counts are preserved under relabelling by an equivalence. -/
private theorem cycleCount_permCongr {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (ψ : X ≃ Y) (τ : Equiv.Perm X) :
    cycleQuotientCount (ψ.permCongr τ) = cycleQuotientCount τ := by
  classical
  have hone : ψ.permCongr 1 = 1 := by
    apply Equiv.ext
    intro y
    rw [Equiv.permCongr_apply]
    exact Equiv.apply_symm_apply ψ y
  have hpow : ∀ n : ℕ, ψ.permCongr (τ ^ n) = (ψ.permCongr τ) ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact hone
    | succ n ih => rw [pow_succ, pow_succ, Equiv.permCongr_mul, ih]
  have htrans : ∀ a b : Y, (ψ.permCongr τ).SameCycle a b ↔
      τ.SameCycle (ψ.symm a) (ψ.symm b) := by
    intro a b
    constructor
    · intro h
      obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
      have hpowm : ((ψ.permCongr τ) ^ m) = ψ.permCongr (τ ^ m) := (hpow m).symm
      rw [hpowm, Equiv.permCongr_apply] at hm
      have hval : (τ ^ m) (ψ.symm a) = ψ.symm b := by
        have hcongr := congrArg ψ.symm hm
        rwa [Equiv.symm_apply_apply] at hcongr
      exact ⟨(m : ℤ), by rw [zpow_natCast]; exact hval⟩
    · intro h
      obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
      refine ⟨(m : ℤ), ?_⟩
      rw [zpow_natCast]
      have hpowm : ((ψ.permCongr τ) ^ m) a = ψ ((τ ^ m) (ψ.symm a)) := by
        rw [← hpow m, Equiv.permCongr_apply]
      rw [hpowm, hm, Equiv.apply_symm_apply]
  have hmap1 : ∀ a b : X, τ.SameCycle a b →
      (ψ.permCongr τ).SameCycle (ψ a) (ψ b) := by
    intro a b h
    have h' : τ.SameCycle (ψ.symm (ψ a)) (ψ.symm (ψ b)) := by
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (htrans _ _).mpr h'
  have hmap2 : ∀ a b : Y, (ψ.permCongr τ).SameCycle a b →
      τ.SameCycle (ψ.symm a) (ψ.symm b) := fun a b h ↦ (htrans a b).mp h
  set fwd : Quotient (Equiv.Perm.SameCycle.setoid τ) →
      Quotient (Equiv.Perm.SameCycle.setoid (ψ.permCongr τ)) :=
    Quotient.map ψ (fun a b h ↦ hmap1 a b h) with hfwd
  set bwd : Quotient (Equiv.Perm.SameCycle.setoid (ψ.permCongr τ)) →
      Quotient (Equiv.Perm.SameCycle.setoid τ) :=
    Quotient.map ψ.symm (fun a b h ↦ hmap2 a b h) with hbwd
  have hleft : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid τ), bwd (fwd q) = q := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    rw [hfwd, hbwd, Quotient.map_mk, Quotient.map_mk]
    congr 1
    exact Equiv.symm_apply_apply ψ x
  have hright : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid (ψ.permCongr τ)),
      fwd (bwd q) = q := by
    intro q
    refine Quotient.inductionOn q ?_
    intro y
    rw [hfwd, hbwd, Quotient.map_mk, Quotient.map_mk]
    congr 1
    exact Equiv.apply_symm_apply ψ y
  have e : Quotient (Equiv.Perm.SameCycle.setoid τ) ≃
      Quotient (Equiv.Perm.SameCycle.setoid (ψ.permCongr τ)) :=
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright }
  rw [cycleQuotientCount, cycleQuotientCount, Nat.card_congr e]

/-- Relabelling commutes with inversion. -/
private theorem permCongr_inv {X Y : Type*} (ψ : X ≃ Y) (τ : Equiv.Perm X) :
    ψ.permCongr (τ⁻¹) = (ψ.permCongr τ)⁻¹ := by
  apply Equiv.ext
  intro y
  rw [Equiv.permCongr_apply]
  have h : (ψ.permCongr τ) (ψ (τ⁻¹ (ψ.symm y))) = y := by
    rw [Equiv.permCongr_apply]
    simp
  have h2 := Equiv.symm_apply_apply (ψ.permCongr τ) (ψ (τ⁻¹ (ψ.symm y)))
  rw [h] at h2
  exact h2.symm

/-- Following `σ` on `J` in the face is fixing `σ '' J` in `α`. -/
private theorem face_eq_iff_fix {n : ℕ} (σ : Equiv.Perm (Fin n)) (J : Finset (Fin n))
    (α : Equiv.Perm (Fin n)) :
    (∀ j ∈ J, ((α⁻¹ * σ) j) = σ j) ↔
      (∀ s ∈ Finset.image ⇑σ J, α s = s) := by
  constructor
  · intro h s hs
    obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp hs
    have h1 : α⁻¹ (σ j) = σ j := by
      rw [← Equiv.Perm.mul_apply]
      exact h j hjJ
    have h2 := congrArg (fun x ↦ α x) h1
    have h3 : α (α⁻¹ (σ j)) = σ j := Equiv.apply_symm_apply α (σ j)
    rw [h3] at h2
    exact h2.symm
  · intro h j hjJ
    have hmem : σ j ∈ Finset.image ⇑σ J := Finset.mem_image.mpr ⟨j, hjJ, rfl⟩
    have hinv := inv_fix_of_fix α _ h (σ j) hmem
    rw [Equiv.Perm.mul_apply]
    exact hinv

private theorem card_le_fixedPoints_card {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (T : Finset α) (hT : ∀ t ∈ T, σ t = t) :
    T.card ≤ Fintype.card (Function.fixedPoints σ) := by
  have hsub : T ⊆ Finset.univ.filter (fun x ↦ σ x = x) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hT t ht
  calc T.card ≤ (Finset.univ.filter (fun x ↦ σ x = x)).card :=
        Finset.card_le_card hsub
    _ = Fintype.card (Function.fixedPoints σ) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Function.mem_fixedPoints]
        exact Iff.rfl

/-- The fiber over a set of forced buds counts `H(n - i, k - i)`: removing the forced
fixed points leaves a unicellular hypermonopole on the remaining points. -/
private theorem fiber_card {n k : ℕ} (hn : 2 ≤ n) (_hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    (J : Finset (Fin n)) :
    Fintype.card {α : Equiv.Perm (Fin n) //
      cycleQuotientCount (α⁻¹ * finRotate n) = 1 ∧
        (∀ s ∈ Finset.image ⇑(finRotate n) J, α s = s) ∧
        cycleQuotientCount α = k} =
      cyclicProductNumber (n - J.card) (k - J.card) := by
  classical
  set σ : Equiv.Perm (Fin n) := finRotate n with hσdef
  set S : Finset (Fin n) := Finset.image ⇑σ J with hSdef
  have hσinj : Function.Injective ⇑σ := Equiv.injective σ
  have hScard : S.card = J.card := by
    rw [hSdef]
    exact Finset.card_image_of_injective J hσinj
  have hσ1 : cycleQuotientCount σ = 1 := cycleCount_finRotate hn
  have hJn : J.card ≤ n := by
    have hle := Finset.card_le_card (Finset.subset_univ J)
    rwa [Finset.card_univ, Fintype.card_fin] at hle
  by_cases hJi : J.card < k
  · have hm2 : 2 ≤ n - J.card := by omega
    have hcardT : Fintype.card {t : Fin n // t ∉ S} = n - J.card := by
      rw [Fintype.card_subtype]
      have hfilter : Finset.univ.filter (fun x ↦ x ∉ S) = Finset.univ \ S := by
        ext x
        simp [Finset.mem_sdiff]
      rw [hfilter, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, hScard]
    obtain ⟨t₀⟩ := Fintype.card_pos_iff.mp
      (show 0 < Fintype.card {t : Fin n // t ∉ S} by omega)
    obtain ⟨σ', hσchar, hσ'1⟩ := skipCycle σ hσ1 S t₀
    have hR : ∀ a : {α : Equiv.Perm (Fin n) //
          cycleQuotientCount (α⁻¹ * σ) = 1 ∧ (∀ s ∈ S, α s = s) ∧
            cycleQuotientCount α = k},
        ∃ α' : Equiv.Perm {t : Fin n // t ∉ S}, (∀ t, (α' t).1 = a.1 t.1) ∧
          (∀ t, ((α'⁻¹) t).1 = a.1⁻¹ t.1) :=
      fun a ↦ restrictPerm a.1 S a.2.2.1
    choose fwd hfwd1 hfwd2 using hR
    have hE : ∀ b : {α' : Equiv.Perm {t : Fin n // t ∉ S} //
          cycleQuotientCount ((α'⁻¹) * σ') = 1 ∧
            cycleQuotientCount α' = k - J.card},
        ∃ α : Equiv.Perm (Fin n), (∀ s ∈ S, α s = s) ∧
          (∀ t : {t : Fin n // t ∉ S}, α t.1 = (b.1 t).1) ∧
          (∀ t : {t : Fin n // t ∉ S}, α⁻¹ t.1 = (((b.1)⁻¹) t).1) :=
      fun b ↦ extendPerm S b.1
    choose bwd hbwd1 hbwd2 hbwd3 using hE
    have hto1 : ∀ a : {α : Equiv.Perm (Fin n) //
          cycleQuotientCount (α⁻¹ * σ) = 1 ∧ (∀ s ∈ S, α s = s) ∧
            cycleQuotientCount α = k},
        cycleQuotientCount (((fwd a)⁻¹) * σ') = 1 := by
      intro a
      exact (face_count_iff a.1 σ S a.2.2.1 (fwd a) σ' (hfwd2 a) hσchar t₀
        hσ1).mp a.2.1
    have hto2 : ∀ a : {α : Equiv.Perm (Fin n) //
          cycleQuotientCount (α⁻¹ * σ) = 1 ∧ (∀ s ∈ S, α s = s) ∧
            cycleQuotientCount α = k},
        cycleQuotientCount (fwd a) = k - J.card := by
      intro a
      have htr := cycleCount_restrict a.1 S a.2.2.1 (fwd a) (hfwd1 a)
      rw [a.2.2.2, hScard] at htr
      omega
    have hfrom1 : ∀ b : {α' : Equiv.Perm {t : Fin n // t ∉ S} //
          cycleQuotientCount ((α'⁻¹) * σ') = 1 ∧
            cycleQuotientCount α' = k - J.card},
        cycleQuotientCount ((bwd b)⁻¹ * σ) = 1 := by
      intro b
      exact (face_count_iff (bwd b) σ S (hbwd1 b) b.1 σ'
        (fun t ↦ (hbwd3 b t).symm) hσchar t₀ hσ1).mpr b.2.1
    have hfrom2 : ∀ b : {α' : Equiv.Perm {t : Fin n // t ∉ S} //
          cycleQuotientCount ((α'⁻¹) * σ') = 1 ∧
            cycleQuotientCount α' = k - J.card},
        cycleQuotientCount (bwd b) = k := by
      intro b
      have htr := cycleCount_restrict (bwd b) S (hbwd1 b) b.1
        (fun t ↦ (hbwd2 b t).symm)
      rw [b.2.2, hScard] at htr
      omega
    have hleft : ∀ a : {α : Equiv.Perm (Fin n) //
          cycleQuotientCount (α⁻¹ * σ) = 1 ∧ (∀ s ∈ S, α s = s) ∧
            cycleQuotientCount α = k},
        bwd ⟨fwd a, hto1 a, hto2 a⟩ = a.1 := by
      intro a
      apply Equiv.ext
      intro x
      by_cases hx : x ∈ S
      · rw [hbwd1 _ x hx, a.2.2.1 x hx]
      · exact (hbwd2 _ ⟨x, hx⟩).trans (hfwd1 a ⟨x, hx⟩)
    have hright : ∀ b : {α' : Equiv.Perm {t : Fin n // t ∉ S} //
          cycleQuotientCount ((α'⁻¹) * σ') = 1 ∧
            cycleQuotientCount α' = k - J.card},
        fwd ⟨bwd b, hfrom1 b, hbwd1 b, hfrom2 b⟩ = b.1 := by
      intro b
      apply Equiv.ext
      intro t
      apply Subtype.ext
      exact (hfwd1 _ t).trans (hbwd2 b t)
    have efiber : {α : Equiv.Perm (Fin n) //
          cycleQuotientCount (α⁻¹ * σ) = 1 ∧ (∀ s ∈ S, α s = s) ∧
            cycleQuotientCount α = k} ≃
        {α' : Equiv.Perm {t : Fin n // t ∉ S} //
          cycleQuotientCount ((α'⁻¹) * σ') = 1 ∧
            cycleQuotientCount α' = k - J.card} :=
      { toFun := fun a ↦ ⟨fwd a, hto1 a, hto2 a⟩
        invFun := fun b ↦ ⟨bwd b, hfrom1 b, hbwd1 b, hfrom2 b⟩
        left_inv := fun a ↦ Subtype.ext (hleft a)
        right_inv := fun b ↦ Subtype.ext (hright b) }
    have hsmall : Fintype.card {α' : Equiv.Perm {t : Fin n // t ∉ S} //
          cycleQuotientCount ((α'⁻¹) * σ') = 1 ∧
            cycleQuotientCount α' = k - J.card} =
        cyclicProductNumber (n - J.card) (k - J.card) := by
      have hψ : Fintype.card {t : Fin n // t ∉ S} = n - J.card := hcardT
      set ψ : {t : Fin n // t ∉ S} ≃ Fin (n - J.card) :=
        Fintype.equivFinOfCardEq hψ with hψdef
      have hσ''1 : cycleQuotientCount (ψ.permCongr σ') = 1 := by
        rw [cycleCount_permCongr]
        exact hσ'1
      have etransport : {α' : Equiv.Perm {t : Fin n // t ∉ S} //
            cycleQuotientCount ((α'⁻¹) * σ') = 1 ∧
              cycleQuotientCount α' = k - J.card} ≃
          {α'' : Equiv.Perm (Fin (n - J.card)) //
            cycleQuotientCount (((α''⁻¹)) * (ψ.permCongr σ')) = 1 ∧
              cycleQuotientCount α'' = k - J.card} := by
        refine Equiv.subtypeEquiv ψ.permCongr (fun α' ↦ ?_)
        have hmul : ψ.permCongr ((α'⁻¹) * σ') =
            (ψ.permCongr α')⁻¹ * (ψ.permCongr σ') := by
          rw [Equiv.permCongr_mul, permCongr_inv]
        rw [← hmul, cycleCount_permCongr, cycleCount_permCongr]
      have hcardA' : Fintype.card {α' : Equiv.Perm {t : Fin n // t ∉ S} //
            cycleQuotientCount ((α'⁻¹) * σ') = 1 ∧
              cycleQuotientCount α' = k - J.card} =
          Fintype.card {α'' : Equiv.Perm (Fin (n - J.card)) //
            cycleQuotientCount (((α''⁻¹)) * (ψ.permCongr σ')) = 1 ∧
              cycleQuotientCount α'' = k - J.card} :=
        Fintype.card_congr etransport
      have hconj : IsConj (ψ.permCongr σ') (finRotate (n - J.card)) := by
        rw [Equiv.Perm.isConj_iff_cycleType_eq,
          cycleType_eq_of_cycleCount_eq_one _ _ (Fintype.card_fin _) hm2 hσ''1,
          cycleType_finRotate_of_le hm2]
      obtain ⟨g, hg⟩ := isConj_iff.mp hconj
      have hcardA'' : Fintype.card {α'' : Equiv.Perm (Fin (n - J.card)) //
            cycleQuotientCount (((α''⁻¹)) * (ψ.permCongr σ')) = 1 ∧
              cycleQuotientCount α'' = k - J.card} =
          Fintype.card {α'' : Equiv.Perm (Fin (n - J.card)) //
            cycleQuotientCount ((α''⁻¹) * finRotate (n - J.card)) = 1 ∧
              cycleQuotientCount α'' = k - J.card} := by
        refine Fintype.card_congr
          (Equiv.subtypeEquiv (MulAut.conj g).toEquiv fun α'' ↦ ?_)
        have hmul : (g * (α''⁻¹) * g⁻¹) * (g * (ψ.permCongr σ') * g⁻¹) =
            g * (((α''⁻¹)) * (ψ.permCongr σ')) * g⁻¹ := by group
        have hinv : (g * α'' * g⁻¹)⁻¹ = g * (α''⁻¹) * g⁻¹ := by group
        simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
        rw [hinv, ← hg, hmul, cycleCount_conj, cycleCount_conj]
      rw [hcardA', hcardA'']
      exact card_unicellular_hypermonopoles_finRotate _ _
    calc Fintype.card {α : Equiv.Perm (Fin n) //
            cycleQuotientCount (α⁻¹ * σ) = 1 ∧ (∀ s ∈ S, α s = s) ∧
              cycleQuotientCount α = k}
          = Fintype.card {α' : Equiv.Perm {t : Fin n // t ∉ S} //
            cycleQuotientCount ((α'⁻¹) * σ') = 1 ∧
              cycleQuotientCount α' = k - J.card} := Fintype.card_congr efiber
        _ = cyclicProductNumber (n - J.card) (k - J.card) := hsmall
  · have hle : k ≤ J.card := by omega
    have hsub : Fintype.card {α : Equiv.Perm (Fin n) //
          cycleQuotientCount (α⁻¹ * σ) = 1 ∧ (∀ s ∈ S, α s = s) ∧
            cycleQuotientCount α = k} = 0 := by
      refine Fintype.card_eq_zero_iff.mpr ⟨fun a ↦ ?_⟩
      have hSle : S.card ≤ Fintype.card (Function.fixedPoints a.1) :=
        card_le_fixedPoints_card a.1 S a.2.2.1
      have hFixle := fixed_card_le_cycleCount a.1
      rw [a.2.2.2] at hFixle
      rw [hScard] at hSle
      have hFixeq : Fintype.card (Function.fixedPoints a.1) = k := by omega
      have hfixmem : ∀ s : Function.fixedPoints a.1, a.1 s.1 = s.1 :=
        fun s ↦ Function.mem_fixedPoints.mp s.2
      have hinj : Function.Injective (fun s : Function.fixedPoints a.1 ↦
          (Quotient.mk _ s.1 :
            Quotient (Equiv.Perm.SameCycle.setoid a.1))) := by
        intro s₁ s₂ h
        have hxy : a.1.SameCycle s₁.1 s₂.1 := Quotient.exact h
        have hval : s₁.1 = s₂.1 := hxy.eq_of_left (hfixmem s₁)
        exact Subtype.ext hval
      have hcardQ : Fintype.card
          (Quotient (Equiv.Perm.SameCycle.setoid a.1)) = k := by
        rw [← Nat.card_eq_fintype_card, ← cycleQuotientCount, a.2.2.2]
      have hsurj : Function.Surjective (fun s : Function.fixedPoints a.1 ↦
          (Quotient.mk _ s.1 :
            Quotient (Equiv.Perm.SameCycle.setoid a.1))) := by
        by_contra hns
        have hlt := Fintype.card_lt_of_injective_not_surjective _ hinj hns
        omega
      have hid : ∀ x, a.1 x = x := by
        intro x
        obtain ⟨s, hs⟩ := hsurj (Quotient.mk _ x)
        have hxy : a.1.SameCycle s.1 x := Quotient.exact hs
        have hval : s.1 = x := hxy.eq_of_left (hfixmem s)
        rw [← hval]
        exact hfixmem s
      have hcard := cycleCount_eq_card_of_forall_fixed a.1 hid
      rw [Fintype.card_fin] at hcard
      rw [a.2.2.2] at hcard
      omega
    rw [hsub]
    have hk0 : k - J.card = 0 := Nat.sub_eq_zero_of_le hle
    rw [hk0, cyclicProductNumber_zero_right]

/-- Inclusion-exclusion for the complement of a union of finsets: the number of elements
of `U` in none of the `E j` is the alternating sum over subsets `J` of the intersections. -/
private theorem card_filter_not_mem {ι X : Type*} [Fintype ι] [Fintype X]
    [DecidableEq ι] [DecidableEq X] (U : Finset X) (E : ι → Finset X) :
    ((U.filter (fun x ↦ ∀ j, x ∉ E j)).card : ℤ) =
      ∑ J ∈ Finset.univ.powerset,
        (-1 : ℤ) ^ J.card * ((U ∩ J.inf E).card : ℤ) := by
  classical
  have per_x : ∀ x ∈ U, (if ∀ j, x ∉ E j then (1 : ℤ) else 0)
      = ∏ j ∈ (Finset.univ : Finset ι), (1 - (if x ∈ E j then (1 : ℤ) else 0)) := by
    intro x _
    by_cases h : ∀ j, x ∉ E j
    · rw [ite_eq_left h]
      refine (Finset.prod_eq_one fun j _ ↦ ?_).symm
      rw [ite_eq_right (h j), sub_zero]
    · rw [ite_eq_right h]
      simp only [not_forall, not_not] at h
      obtain ⟨j, hj⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
      rw [ite_eq_left hj, sub_self]
  have expand : ∀ x ∈ U, (∏ j ∈ (Finset.univ : Finset ι),
        (1 - (if x ∈ E j then (1 : ℤ) else 0)))
      = ∑ J ∈ Finset.univ.powerset,
        (-1 : ℤ) ^ J.card * (if x ∈ J.inf E then (1 : ℤ) else 0) := by
    intro x _
    have hexp : ∀ j : ι, (1 - (if x ∈ E j then (1 : ℤ) else 0))
        = (-(if x ∈ E j then (1 : ℤ) else 0) + 1) := fun j ↦ by ring
    simp only [hexp]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.prod_const_one, mul_one]
    have hneg : (fun i ↦ (-(if x ∈ E i then (1 : ℤ) else 0)))
        = (fun i ↦ (-1) * (if x ∈ E i then (1 : ℤ) else 0)) := by
      ext i
      ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    by_cases h : ∀ i ∈ J, x ∈ E i
    · rw [ite_eq_left ((mem_inf_finset J E x).mpr h)]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [ite_eq_left (h i hi)]
    · have hmem : x ∉ J.inf E := fun hx ↦ h ((mem_inf_finset J E x).mp hx)
      rw [ite_eq_right hmem]
      rw [not_forall] at h
      obtain ⟨i, hi⟩ := h
      have hiJ : i ∈ J := by
        by_contra hcon
        exact hi (fun hmem ↦ absurd hmem hcon)
      have hni : x ∉ E i := fun hx ↦ hi (fun _ ↦ hx)
      refine Finset.prod_eq_zero hiJ ?_
      rw [ite_eq_right hni]
  calc ((U.filter (fun x ↦ ∀ j, x ∉ E j)).card : ℤ)
      = ∑ x ∈ U, (if ∀ j, x ∉ E j then (1 : ℤ) else 0) :=
        (Finset.sum_boole _ _).symm
    _ = ∑ x ∈ U, ∑ J ∈ Finset.univ.powerset,
          (-1 : ℤ) ^ J.card * (if x ∈ J.inf E then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun x hx ↦ (per_x x hx).trans (expand x hx)
    _ = ∑ J ∈ Finset.univ.powerset, ∑ x ∈ U,
          (-1 : ℤ) ^ J.card * (if x ∈ J.inf E then (1 : ℤ) else 0) :=
        Finset.sum_comm
    _ = ∑ J ∈ Finset.univ.powerset,
          (-1 : ℤ) ^ J.card * ((U ∩ J.inf E).card : ℤ) := by
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        have hfilter : U.filter (fun x ↦ x ∈ U ∩ J.inf E) = U ∩ J.inf E := by
          ext x
          simp [Finset.mem_inter]
        rw [← hfilter, ← Finset.sum_boole, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        congr 1
        by_cases hx' : x ∈ J.inf E
        · rw [ite_eq_left hx', ite_eq_left (Finset.mem_inter.mpr ⟨hx, hx'⟩)]
        · rw [ite_eq_right hx', ite_eq_right (fun h ↦ hx' (Finset.mem_inter.mp h).2)]

/-- Inclusion-exclusion for any finset characterized as the complement-avoiders. -/
private theorem card_filter_not_mem' {ι X : Type*} [Fintype ι] [Fintype X]
    [DecidableEq ι] [DecidableEq X] (U : Finset X) (E : ι → Finset X)
    (F : Finset X) (hF : ∀ x, x ∈ F ↔ x ∈ U ∧ ∀ j, x ∉ E j) :
    (F.card : ℤ) =
      ∑ J ∈ Finset.univ.powerset,
        (-1 : ℤ) ^ J.card * ((U ∩ J.inf E).card : ℤ) := by
  have hEq : F = U.filter (fun x ↦ ∀ j, x ∉ E j) := by
    ext x
    simp only [hF, Finset.mem_filter]
  rw [hEq]
  exact card_filter_not_mem U E

/-- Grouping the inclusion-exclusion sum by subset size gives the binomial-weighted sum. -/
private theorem sum_powerset_card_eq {n k : ℕ} (hkn : k ≤ n) :
    (∑ J ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ℤ) ^ J.card *
        (cyclicProductNumber (n - J.card) (k - J.card) : ℤ)) =
      ∑ i ∈ Finset.range k,
        (-1) ^ i * (n.choose i : ℤ) * cyclicProductNumber (n - i) (k - i) := by
  classical
  have hmaps : ∀ J ∈ (Finset.univ : Finset (Fin n)).powerset,
      J.card ∈ Finset.range (n + 1) := by
    intro J hJ
    rw [Finset.mem_range]
    have hle : J.card ≤ n := by
      have hle2 := Finset.card_le_card (Finset.subset_univ J)
      rwa [Finset.card_univ, Fintype.card_fin] at hle2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun J ↦ (-1 : ℤ) ^ J.card *
      (cyclicProductNumber (n - J.card) (k - J.card) : ℤ))]
  have hfiber : ∀ i ∈ Finset.range (n + 1),
      (∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun J ↦ J.card = i),
        (-1 : ℤ) ^ J.card * (cyclicProductNumber (n - J.card) (k - J.card) : ℤ)) =
        (n.choose i : ℤ) * ((-1 : ℤ) ^ i *
          (cyclicProductNumber (n - i) (k - i) : ℤ)) := by
    intro i hi
    have hfeq : (Finset.univ : Finset (Fin n)).powerset.filter
          (fun J ↦ J.card = i) =
        Finset.powersetCard i (Finset.univ : Finset (Fin n)) := by
      ext J
      simp [Finset.mem_powersetCard]
    rw [hfeq]
    have hcongr : ∀ J ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
        (-1 : ℤ) ^ J.card * (cyclicProductNumber (n - J.card) (k - J.card) : ℤ) =
          (-1 : ℤ) ^ i * (cyclicProductNumber (n - i) (k - i) : ℤ) := by
      intro J hJ
      have hcard : J.card = i := (Finset.mem_powersetCard.mp hJ).2
      rw [hcard]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  trans ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) *
    ((-1 : ℤ) ^ i * (cyclicProductNumber (n - i) (k - i) : ℤ))
  · exact Finset.sum_congr rfl hfiber
  · have hle : Finset.range k ⊆ Finset.range (n + 1) :=
      Finset.range_subset.mpr (fun x hx ↦ Finset.mem_range.mpr (by omega))
    have hvan : ∀ i ∈ Finset.range (n + 1), i ∉ Finset.range k →
        (n.choose i : ℤ) * ((-1 : ℤ) ^ i *
          (cyclicProductNumber (n - i) (k - i) : ℤ)) = 0 := by
      intro i hi1 hi2
      rw [Finset.mem_range] at hi1 hi2
      have hki : k - i = 0 := by omega
      rw [hki, cyclicProductNumber_zero_right]
      simp
    rw [← Finset.sum_subset hle hvan]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

end card_reduced_unicellular_hypermonopoles_finRotate

open card_reduced_unicellular_hypermonopoles_finRotate in
/-- **Counting reduced unicellular hypermonopoles with a cyclic vertex permutation.** Let
$n \ge 2$ and $k \ge 1$ be natural numbers with $2k \le n$, let $\sigma$ be the cyclic
permutation $i \mapsto i + 1$ (modulo $n$) of $\{0, 1, \dots, n - 1\}$, and write $z(\pi)$ for
the number of cycles of a permutation $\pi$, fixed points included. Let $r(n, k)$ be the number
of permutations $\alpha$ of $\{0, 1, \dots, n - 1\}$ with no fixed point such that
$z(\alpha^{-1} \circ \sigma) = 1$ and $z(\alpha) = k$. Then, in terms of the cyclic product
numbers $H$,

$$r(n, k) = \sum_{i=0}^{k-1} (-1)^i \binom{n}{i} H(n - i, k - i).$$

In the terms of the source, $r(n, k)$ counts the reduced unicellular hypermonopoles
$(\sigma, \alpha)$ with $\sigma = (1, \dots, n)$ and $z(\alpha) = k$.

Source: Robert Cori and Gábor Hetyei, *On Reduced Unicellular Hypermonopoles*, Journal of
Integer Sequences 28 (2025), Article 25.3.3, Proposition 12 (`jis-2025-25.3.3-prop-12`). -/
public theorem card_reduced_unicellular_hypermonopoles_finRotate {n k : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (Fintype.card {α : Equiv.Perm (Fin n) //
      cycleQuotientCount (α⁻¹ * finRotate n) = 1 ∧ (∀ i, α i ≠ i) ∧
        cycleQuotientCount α = k} : ℤ) =
      ∑ i ∈ Finset.range k,
        (-1) ^ i * (n.choose i : ℤ) * cyclicProductNumber (n - i) (k - i)
    := by
  set σ : Equiv.Perm (Fin n) := finRotate n with hσdef
  set U : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun α ↦ cycleQuotientCount (α⁻¹ * σ) = 1 ∧
      cycleQuotientCount α = k) with hUdef
  set E : Fin n → Finset (Equiv.Perm (Fin n)) :=
    fun j ↦ Finset.univ.filter (fun α ↦ ((α⁻¹ * σ) j) = σ j) with hEdef
  have hLHS : Fintype.card {α : Equiv.Perm (Fin n) //
        cycleQuotientCount (α⁻¹ * σ) = 1 ∧ (∀ i, α i ≠ i) ∧
          cycleQuotientCount α = k} =
      (U.filter (fun α ↦ ∀ i, α i ≠ i)).card := by
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun α : Equiv.Perm (Fin n) ↦
          cycleQuotientCount (α⁻¹ * σ) = 1 ∧ (∀ i, α i ≠ i) ∧
            cycleQuotientCount α = k) =
        U.filter (fun α ↦ ∀ i, α i ≠ i) := by
      ext α
      simp only [hUdef, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hset]
  have hfilter : U.filter (fun α ↦ ∀ i, α i ≠ i) =
      U.filter (fun α ↦ ∀ j, α ∉ E j) := by
    ext α
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hU, hQ⟩
      refine ⟨hU, fun j hjE ↦ ?_⟩
      simp only [hEdef, Finset.mem_filter, Finset.mem_univ, true_and] at hjE
      have hno := (reduced_iff_forall_face_ne_finRotate α).mp hQ j
      exact hno hjE
    · rintro ⟨hU, hE'⟩
      refine ⟨hU, ?_⟩
      apply (reduced_iff_forall_face_ne_finRotate α).mpr
      intro j
      have hjE := hE' j
      simp only [hEdef, Finset.mem_filter, Finset.mem_univ, true_and] at hjE
      exact hjE
  have hIE : ((U.filter (fun α ↦ ∀ j, α ∉ E j)).card : ℤ) =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ J.card * ((U ∩ J.inf E).card : ℤ) :=
    card_filter_not_mem' U E _ (fun x ↦ by simp [Finset.mem_filter])
  rw [hLHS, hfilter]
  trans ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
    (-1 : ℤ) ^ J.card * ((U ∩ J.inf E).card : ℤ)
  · exact hIE
  have hterm : ∀ J ∈ (Finset.univ : Finset (Fin n)).powerset,
      (-1 : ℤ) ^ J.card * ((U ∩ J.inf E).card : ℤ) =
        (-1 : ℤ) ^ J.card *
          (cyclicProductNumber (n - J.card) (k - J.card) : ℤ) := by
    intro J hJ
    congr 1
    have hset : U ∩ J.inf E = Finset.univ.filter (fun α : Equiv.Perm (Fin n) ↦
        cycleQuotientCount (α⁻¹ * σ) = 1 ∧
          (∀ s ∈ Finset.image ⇑σ J, α s = s) ∧
          cycleQuotientCount α = k) := by
      ext α
      simp only [hUdef, hEdef, Finset.mem_inter, mem_inf_finset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, hk'⟩, hJ'⟩
        exact ⟨h1, (face_eq_iff_fix σ J α).mp hJ', hk'⟩
      · rintro ⟨h1, hS, hk'⟩
        exact ⟨⟨h1, hk'⟩, (face_eq_iff_fix σ J α).mpr hS⟩
    have hnat : (U ∩ J.inf E).card =
        cyclicProductNumber (n - J.card) (k - J.card) := by
      rw [hset, ← Fintype.card_subtype]
      exact fiber_card hn hk hkn J
    exact congrArg (Nat.cast : ℕ → ℤ) hnat
  trans ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ℤ) ^ J.card *
    (cyclicProductNumber (n - J.card) (k - J.card) : ℤ)
  · exact Finset.sum_congr rfl hterm
  · have hkn' : k ≤ n := by omega
    exact sum_powerset_card_eq hkn'

end MetaMathlibExt
