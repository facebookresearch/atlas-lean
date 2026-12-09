/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin

/-!
# Excedance generating function of involutions

We prove the exponential generating function identity for excedance- and
cycle-weighted involutions: the weighted counts satisfy a two-step recurrence,
so the exponential generating function satisfies a first-order linear
differential equation whose unique solution with constant term `1` is
`exp (q * (u + x * u ^ 2 / 2))`.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated Stirling Eulerian
  Numbers and Their $q$-Analogues*, Journal of Integer Sequences 28 (2025), Article 25.5.7,
  Corollary 39.
-/

namespace MetaMathlibExt

namespace involutionEGF_q_eq_exp

private noncomputable def weight {R : Type*} [CommRing R] (x q : R) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) : R :=
  x ^ excedanceCount n σ * q ^ cycleQuotientCount σ

private noncomputable def W {R : Type*} [CommRing R] (x q : R) (n : ℕ) : R :=
  ∑ σ : Equiv.Perm (Fin n),
    (if IsRMinusAssociatedCyclePerm 2 n σ then weight x q n σ else 0)

private noncomputable def S {R : Type*} [CommRing R] (x q : R) (n : ℕ)
    (s : Finset (Fin n)) : R :=
  ∑ σ : Equiv.Perm (Fin n),
    (if IsRMinusAssociatedCyclePerm 2 n σ ∧ ∀ j ∈ s, σ j = j
      then weight x q n σ else 0)

private theorem sum_if_congr_full {R : Type*} [CommRing R] {n : ℕ}
    (P Q : Equiv.Perm (Fin n) → Prop) [DecidablePred P] [DecidablePred Q]
    (f g : Equiv.Perm (Fin n) → R) (h : ∀ σ, P σ ↔ Q σ)
    (hf : ∀ σ, P σ → f σ = g σ) :
    (∑ σ, if P σ then f σ else 0) = ∑ σ, if Q σ then g σ else 0 := by
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases hP : P σ <;> by_cases hQ : Q σ
  · simp [hP, hQ, hf σ hP]
  · exact absurd ((h σ).mp hP) hQ
  · exact absurd ((h σ).mpr hQ) hP
  · simp [hP, hQ]

private theorem sum_decomposeFin {R : Type*} [CommRing R] {n : ℕ}
    (F : Equiv.Perm (Fin (n + 1)) → R) :
    ∑ τ, F τ =
      ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n),
        F (Equiv.Perm.decomposeFin.symm (p, e)) := by
  calc ∑ τ, F τ
      = ∑ _pe : Fin (n + 1) × Equiv.Perm (Fin n),
          F (Equiv.Perm.decomposeFin.symm _pe) :=
        Fintype.sum_equiv Equiv.Perm.decomposeFin _ _
          (fun τ => congrArg F (Equiv.symm_apply_apply _ _).symm)
    _ = _ := Fintype.sum_prod_type _

private theorem sum_if_mul {R : Type*} [CommRing R] {n : ℕ}
    (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] (c : R)
    (f : Equiv.Perm (Fin n) → R) :
    (∑ σ, if P σ then c * f σ else 0) = c * ∑ σ, if P σ then f σ else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases hP : P σ <;> simp [hP]

private def drop0 {n : ℕ} (s : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.succ ∈ s)

private theorem mem_drop0 {n : ℕ} (s : Finset (Fin (n + 1))) (i : Fin n) :
    i ∈ drop0 s ↔ i.succ ∈ s := by
  simp [drop0]

private theorem card_drop0_of_mem {n : ℕ} (s : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∈ s) : (drop0 s).card = s.card - 1 := by
  have himg : Finset.image Fin.succ (drop0 s) = s.erase 0 := by
    ext y
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.succ_ne_zero i, (mem_drop0 s i).mp hi⟩
    · intro hy
      cases y using Fin.cases with
      | zero => exact absurd rfl hy.1
      | succ i =>
        exact ⟨i, (mem_drop0 s i).mpr hy.2, rfl⟩
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ (Fin.succ_injective n)] at hcard
  rw [Finset.card_erase_of_mem h0] at hcard
  exact hcard

private theorem card_drop0_of_notMem {n : ℕ} (s : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∉ s) : (drop0 s).card = s.card := by
  have himg : Finset.image Fin.succ (drop0 s) = s := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (mem_drop0 s i).mp hi
    · intro hy
      cases y using Fin.cases with
      | zero => exact absurd hy h0
      | succ i =>
        exact ⟨i, (mem_drop0 s i).mpr hy, rfl⟩
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ (Fin.succ_injective n)] at hcard
  exact hcard

private theorem invol_iff_forall_apply_apply {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    IsRMinusAssociatedCyclePerm 2 n σ ↔ ∀ x, σ (σ x) = x := by
  constructor
  · intro h x
    by_cases hx : σ x = x
    · simp [hx]
    · by_contra hcon
      have hmem : x ∈ σ.support := Equiv.Perm.mem_support.mpr hx
      have hle : (σ.cycleOf x).support.card ≤ 2 := by
        have hmem' : ((Finset.card ∘ Equiv.Perm.support) (σ.cycleOf x)) ∈
            σ.cycleType.toFinset := by
          rw [Equiv.Perm.cycleType_def, Multiset.mem_toFinset, Multiset.mem_map]
          exact ⟨σ.cycleOf x, Finset.mem_val.mpr
            (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hmem), rfl⟩
        have h2 := h.2 _ hmem'
        simpa [Function.comp_apply] using h2
      have hx1 : x ∈ (σ.cycleOf x).support := by
        rw [Equiv.Perm.mem_support_cycleOf_iff]
        exact ⟨Equiv.Perm.SameCycle.refl σ x, hmem⟩
      have hx2 : σ x ∈ (σ.cycleOf x).support := by
        rw [Equiv.Perm.mem_support_cycleOf_iff]
        refine ⟨⟨((1 : ℕ) : ℤ), ?_⟩, hmem⟩
        rw [zpow_natCast, pow_one]
      have hx3 : σ (σ x) ∈ (σ.cycleOf x).support := by
        rw [Equiv.Perm.mem_support_cycleOf_iff]
        refine ⟨⟨((2 : ℕ) : ℤ), ?_⟩, hmem⟩
        rw [zpow_natCast, pow_two, Equiv.Perm.mul_apply]
      have h23 : σ (σ x) ≠ σ x := by
        intro hcon2
        have hsymm := congrArg (fun y => σ.symm y) hcon2
        simp only [Equiv.symm_apply_apply] at hsymm
        exact hx hsymm
      have hsub : ({x, σ x, σ (σ x)} : Finset (Fin n)) ⊆
          (σ.cycleOf x).support := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hx1
        · exact hx2
        · exact hx3
      have h3 : ({x, σ x, σ (σ x)} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hx, Ne.symm hcon]),
          Finset.card_insert_of_notMem (by simp [Ne.symm h23]),
          Finset.card_singleton]
      have hge := Finset.card_le_card hsub
      rw [h3] at hge
      omega
  · intro h
    refine ⟨fun i _ => one_le_two, fun m hm => ?_⟩
    rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map] at hm
    obtain ⟨g, hgmem, rfl⟩ := hm
    obtain ⟨hg, hagree⟩ :=
      Equiv.Perm.mem_cycleFactorsFinset_iff.mp (Finset.mem_val.mp hgmem)
    obtain ⟨x, hx⟩ := hg.nonempty_support
    have hsq : ∀ z, (σ ^ 2) z = z := by
      intro z
      rw [pow_two, Equiv.Perm.mul_apply]
      exact h z
    have hpair : ∀ s : ℕ, ((σ ^ s) x = x ∨ (σ ^ s) x = σ x) ∧
        ((σ ^ (s + 1)) x = x ∨ (σ ^ (s + 1)) x = σ x) := by
      intro s
      induction s with
      | zero => refine ⟨Or.inl ?_, Or.inr ?_⟩ <;> simp
      | succ s ih =>
        refine ⟨ih.2, ?_⟩
        have hstep : (σ ^ (s + 1 + 1)) x = (σ ^ s) x := by
          rw [show s + 1 + 1 = s + 2 by omega, pow_add, Equiv.Perm.mul_apply, hsq]
        rw [hstep]
        exact ih.1
    have hsub : g.support ⊆ ({x, σ x} : Finset (Fin n)) := by
      intro y hy
      have hgxy : g.SameCycle x y := hg.sameCycle
        (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
      obtain ⟨t, ht⟩ := hgxy.exists_nat_pow_eq
      have htrans : ∀ t : ℕ, (σ ^ t) x = (g ^ t) x := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          have hmem' : (g ^ t) x ∈ g.support := by
            have hsc : g.SameCycle x ((g ^ t) x) :=
              ⟨(t : ℤ), by rw [zpow_natCast]⟩
            have hne : g ((g ^ t) x) ≠ (g ^ t) x := by
              intro hcon
              exact Equiv.Perm.mem_support.mp hx
                ((hsc.apply_eq_self_iff).mpr hcon)
            exact Equiv.Perm.mem_support.mpr hne
          calc (σ ^ (t + 1)) x = σ ((σ ^ t) x) := by
                rw [pow_succ', Equiv.Perm.mul_apply]
            _ = σ ((g ^ t) x) := by rw [ih]
            _ = g ((g ^ t) x) := (hagree _ hmem').symm
            _ = (g ^ (t + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
      have hSame : σ.SameCycle x y := ⟨(t : ℤ), by rw [zpow_natCast, htrans t, ht]⟩
      obtain ⟨s, hs⟩ := hSame.exists_nat_pow_eq
      have hmem2 : (σ ^ s) x = x ∨ (σ ^ s) x = σ x := (hpair s).1
      rw [← hs]
      simpa using hmem2
    have hle : g.support.card ≤ 2 :=
      calc g.support.card ≤ ({x, σ x} : Finset (Fin n)).card :=
            Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    simpa [Function.comp_apply] using hle

private theorem swap_zero_zero {n : ℕ} (y : Fin (n + 1)) (hy : y ≠ 0) :
    Equiv.swap (0 : Fin (n + 1)) 0 y = y :=
  Equiv.swap_apply_of_ne_of_ne hy hy

private theorem invol_decomposeFin_zero {n : ℕ} (e : Equiv.Perm (Fin n)) :
    IsRMinusAssociatedCyclePerm 2 (n + 1)
        (Equiv.Perm.decomposeFin.symm (0, e)) ↔
      IsRMinusAssociatedCyclePerm 2 n e := by
  rw [invol_iff_forall_apply_apply, invol_iff_forall_apply_apply]
  constructor
  · intro h i
    have h1 := h i.succ
    rw [Equiv.Perm.decomposeFin_symm_apply_succ,
      swap_zero_zero _ (Fin.succ_ne_zero _),
      Equiv.Perm.decomposeFin_symm_apply_succ,
      swap_zero_zero _ (Fin.succ_ne_zero _)] at h1
    exact Fin.succ_injective n h1
  · intro h x
    cases x using Fin.cases with
    | zero => simp [Equiv.Perm.decomposeFin_symm_apply_zero]
    | succ i =>
      rw [Equiv.Perm.decomposeFin_symm_apply_succ,
        swap_zero_zero _ (Fin.succ_ne_zero _),
        Equiv.Perm.decomposeFin_symm_apply_succ,
        swap_zero_zero _ (Fin.succ_ne_zero _), h i]

private theorem invol_decomposeFin_succ {n : ℕ} (j : Fin n)
    (e : Equiv.Perm (Fin n)) :
    IsRMinusAssociatedCyclePerm 2 (n + 1)
        (Equiv.Perm.decomposeFin.symm (j.succ, e)) ↔
      IsRMinusAssociatedCyclePerm 2 n e ∧ e j = j := by
  rw [invol_iff_forall_apply_apply, invol_iff_forall_apply_apply]
  constructor
  · intro h
    have h0 := h 0
    rw [Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ] at h0
    have hej : e j = j := by
      by_cases hcase : (e j).succ = j.succ
      · exact Fin.succ_injective n hcase
      · have hsw := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hcase
        rw [hsw] at h0
        exact absurd h0 (Fin.succ_ne_zero _)
    refine ⟨?_, hej⟩
    intro i
    by_cases hij : i = j
    · rw [hij]
      simp [hej]
    · have h1 := h i.succ
      rw [Equiv.Perm.decomposeFin_symm_apply_succ] at h1
      have hei_ne : e i ≠ j := by
        intro hcon
        exact hij (e.injective (by rw [hcon, hej]))
      have hswap1 : Equiv.swap (0 : Fin (n + 1)) j.succ (e i).succ =
          (e i).succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun hcon => hei_ne (Fin.succ_injective n hcon))
      rw [hswap1, Equiv.Perm.decomposeFin_symm_apply_succ] at h1
      have heei_ne : e (e i) ≠ j := by
        intro hcon
        exact hei_ne (e.injective (by rw [hcon, hej]))
      have hswap2 : Equiv.swap (0 : Fin (n + 1)) j.succ (e (e i)).succ =
          (e (e i)).succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun hcon => heei_ne (Fin.succ_injective n hcon))
      rw [hswap2] at h1
      exact Fin.succ_injective n h1
  · intro h x
    obtain ⟨hinv, hej⟩ := h
    cases x using Fin.cases with
    | zero =>
      rw [Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ, hej]
      exact Equiv.swap_apply_right 0 j.succ
    | succ i =>
      rw [Equiv.Perm.decomposeFin_symm_apply_succ]
      by_cases hij : i = j
      · rw [hij, hej, Equiv.swap_apply_right,
          Equiv.Perm.decomposeFin_symm_apply_zero]
      · have hei_ne : e i ≠ j := by
          intro hcon
          exact hij (e.injective (by rw [hcon, hej]))
        have hswap1 : Equiv.swap (0 : Fin (n + 1)) j.succ (e i).succ =
            (e i).succ :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (fun hcon => hei_ne (Fin.succ_injective n hcon))
        rw [hswap1, Equiv.Perm.decomposeFin_symm_apply_succ]
        have heei_ne : e (e i) ≠ j := by
          intro hcon
          exact hei_ne (e.injective (by rw [hcon, hej]))
        have hswap2 : Equiv.swap (0 : Fin (n + 1)) j.succ (e (e i)).succ =
            (e (e i)).succ :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (fun hcon => heei_ne (Fin.succ_injective n hcon))
        rw [hswap2, hinv i]

private theorem excedanceCount_decomposeFin_zero {n : ℕ}
    (e : Equiv.Perm (Fin n)) :
    excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (0, e)) =
      excedanceCount n e := by
  simp only [excedanceCount_eq_sum, Fin.sum_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, lt_irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hswap : Equiv.swap (0 : Fin (n + 1)) 0 (e i).succ = (e i).succ :=
    swap_zero_zero _ (Fin.succ_ne_zero _)
  simp only [Equiv.Perm.decomposeFin_symm_apply_succ, hswap,
    Fin.succ_lt_succ_iff]

private theorem excedanceCount_decomposeFin_succ {n : ℕ} (j : Fin n)
    (e : Equiv.Perm (Fin n)) (hej : e j = j) :
    excedanceCount (n + 1) (Equiv.Perm.decomposeFin.symm (j.succ, e)) =
      excedanceCount n e + 1 := by
  simp only [excedanceCount_eq_sum, Fin.sum_univ_succ]
  have h00 : (if (0 : Fin (n + 1)) <
      Equiv.Perm.decomposeFin.symm (j.succ, e) 0 then (1 : ℕ) else 0) = 1 := by
    rw [Equiv.Perm.decomposeFin_symm_apply_zero]
    have hpos : (0 : Fin (n + 1)) < j.succ :=
      Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero j)
    simp [hpos]
  rw [h00, add_comm (1 : ℕ)]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hij : i = j
  · rw [hij]
    have hτ : Equiv.Perm.decomposeFin.symm (j.succ, e) j.succ = 0 := by
      rw [Equiv.Perm.decomposeFin_symm_apply_succ, hej, Equiv.swap_apply_right]
    rw [hτ, hej]
    simp
  · have hei_ne : e i ≠ j := by
      intro hcon
      exact hij (e.injective (by rw [hcon, hej]))
    have hτ : Equiv.Perm.decomposeFin.symm (j.succ, e) i.succ = (e i).succ := by
      rw [Equiv.Perm.decomposeFin_symm_apply_succ]
      exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun hcon => hei_ne (Fin.succ_injective n hcon))
    simp only [hτ, Fin.succ_lt_succ_iff]

private theorem weight_decomposeFin_zero {R : Type*} [CommRing R]
    (x q : R) {n : ℕ} (e : Equiv.Perm (Fin n)) :
    weight x q (n + 1) (Equiv.Perm.decomposeFin.symm (0, e)) =
      q * weight x q n e := by
  rw [weight, weight, excedanceCount_decomposeFin_zero,
    cycleQuotientCount_decomposeFin_zero, pow_succ']
  ring

private theorem weight_decomposeFin_succ {R : Type*} [CommRing R]
    (x q : R) {n : ℕ} (j : Fin n) (e : Equiv.Perm (Fin n)) (hej : e j = j) :
    weight x q (n + 1) (Equiv.Perm.decomposeFin.symm (j.succ, e)) =
      x * weight x q n e := by
  rw [weight, weight, excedanceCount_decomposeFin_succ j e hej,
    cycleQuotientCount_decomposeFin_succ, pow_succ']
  ring

private theorem fixes_decomposeFin_zero {n : ℕ} (e : Equiv.Perm (Fin n))
    (s : Finset (Fin (n + 1))) :
    (∀ j ∈ s, Equiv.Perm.decomposeFin.symm (0, e) j = j) ↔
      ∀ i ∈ drop0 s, e i = i := by
  constructor
  · intro h i hi
    have h1 := h i.succ ((mem_drop0 s i).mp hi)
    rw [Equiv.Perm.decomposeFin_symm_apply_succ,
      swap_zero_zero _ (Fin.succ_ne_zero _)] at h1
    exact Fin.succ_injective n h1
  · intro h j hj
    cases j using Fin.cases with
    | zero => exact Equiv.Perm.decomposeFin_symm_apply_zero 0 e
    | succ i =>
      rw [Equiv.Perm.decomposeFin_symm_apply_succ,
        swap_zero_zero _ (Fin.succ_ne_zero _)]
      exact congrArg Fin.succ (h i ((mem_drop0 s i).mpr hj))

private theorem not_fixes_decomposeFin_succ_of_mem {n : ℕ} (j : Fin n)
    (e : Equiv.Perm (Fin n)) (hej : e j = j) (s : Finset (Fin (n + 1)))
    (hj : j.succ ∈ s) :
    ¬ ∀ k ∈ s, Equiv.Perm.decomposeFin.symm (j.succ, e) k = k := by
  intro hfix
  have h1 := hfix j.succ hj
  rw [Equiv.Perm.decomposeFin_symm_apply_succ, hej,
    Equiv.swap_apply_right] at h1
  exact Fin.succ_ne_zero j h1.symm

private theorem fixes_decomposeFin_succ {n : ℕ} (j : Fin n)
    (e : Equiv.Perm (Fin n)) (hej : e j = j)
    (s : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∉ s)
    (hj : j.succ ∉ s) :
    (∀ k ∈ s, Equiv.Perm.decomposeFin.symm (j.succ, e) k = k) ↔
      ∀ i ∈ insert j (drop0 s), e i = i := by
  constructor
  · intro hfix i hi
    simp only [Finset.mem_insert, mem_drop0] at hi
    rcases hi with rfl | hi
    · exact hej
    · have h1 := hfix i.succ hi
      rw [Equiv.Perm.decomposeFin_symm_apply_succ] at h1
      have hij : i ≠ j := by
        intro hcon
        rw [hcon] at hi
        exact hj hi
      have hei_ne : e i ≠ j := by
        intro hcon
        exact hij (e.injective (by rw [hcon, hej]))
      have hsw : Equiv.swap (0 : Fin (n + 1)) j.succ (e i).succ =
          (e i).succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun hcon => hei_ne (Fin.succ_injective n hcon))
      rw [hsw] at h1
      exact Fin.succ_injective n h1
  · intro hfix k hk
    cases k using Fin.cases with
    | zero => exact absurd hk h0
    | succ i =>
      rw [Equiv.Perm.decomposeFin_symm_apply_succ]
      have hij : i ≠ j := by
        intro hcon
        rw [hcon] at hk
        exact hj hk
      have hei_ne : e i ≠ j := by
        intro hcon
        exact hij (e.injective (by rw [hcon, hej]))
      have hsw : Equiv.swap (0 : Fin (n + 1)) j.succ (e i).succ =
          (e i).succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun hcon => hei_ne (Fin.succ_injective n hcon))
      rw [hsw]
      have hi : i ∈ insert j (drop0 s) :=
        Finset.mem_insert_of_mem ((mem_drop0 s i).mpr hk)
      exact congrArg Fin.succ (hfix i hi)

private theorem invol_one (n : ℕ) :
    IsRMinusAssociatedCyclePerm 2 n 1 := by
  refine ⟨fun i _ => one_le_two, fun m hm => ?_⟩
  rw [Equiv.Perm.cycleType_one] at hm
  simp at hm

private theorem cycleQuotientCount_one_fin_zero :
    cycleQuotientCount (1 : Equiv.Perm (Fin 0)) = 0 := by
  rw [cycleQuotientCount_eq]
  simp

private theorem cycleQuotientCount_one_fin_one :
    cycleQuotientCount (1 : Equiv.Perm (Fin 1)) = 1 := by
  have h1 : (1 : Equiv.Perm (Fin 1)) =
      Equiv.Perm.decomposeFin.symm (0, 1) := Subsingleton.elim _ _
  rw [h1, cycleQuotientCount_decomposeFin_zero, cycleQuotientCount_one_fin_zero]

private theorem W_zero {R : Type*} [CommRing R] (x q : R) : W x q 0 = 1 := by
  have he : excedanceCount 0 (1 : Equiv.Perm (Fin 0)) = 0 := by decide
  unfold W
  rw [Fintype.sum_eq_single (1 : Equiv.Perm (Fin 0))
    (fun σ hσ => absurd (Subsingleton.elim σ 1) hσ)]
  simp [invol_one 0, weight, he, cycleQuotientCount_one_fin_zero]

private theorem W_one {R : Type*} [CommRing R] (x q : R) : W x q 1 = q := by
  have he : excedanceCount 1 (1 : Equiv.Perm (Fin 1)) = 0 := by decide
  unfold W
  rw [Fintype.sum_eq_single (1 : Equiv.Perm (Fin 1))
    (fun σ hσ => absurd (Subsingleton.elim σ 1) hσ)]
  simp [invol_one 1, weight, he, cycleQuotientCount_one_fin_one]

private theorem key_induction {R : Type*} [CommRing R] (x q : R) (n : ℕ) :
    (∀ s : Finset (Fin n), S x q n s = q ^ s.card * W x q (n - s.card)) ∧
      W x q (n + 1) = q * W x q n + x * q * (n : R) * W x q (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hQ : ∀ s : Finset (Fin n),
        S x q n s = q ^ s.card * W x q (n - s.card) := by
      intro s
      cases n with
      | zero =>
        have hs : s = ∅ := by
          ext y
          exact y.elim0
        subst hs
        simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero]
        unfold S W
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        simp
      | succ k =>
        have hQk := (ih k (by omega)).1
        unfold S
        simp only [sum_decomposeFin, Fin.sum_univ_succ]
        have hiff0 : ∀ e : Equiv.Perm (Fin k),
            (IsRMinusAssociatedCyclePerm 2 (k + 1)
                (Equiv.Perm.decomposeFin.symm (0, e)) ∧
              ∀ j ∈ s, Equiv.Perm.decomposeFin.symm (0, e) j = j) ↔
            (IsRMinusAssociatedCyclePerm 2 k e ∧
              ∀ i ∈ drop0 s, e i = i) := by
          intro e
          constructor
          · intro he
            exact ⟨(invol_decomposeFin_zero e).mp he.1,
              (fixes_decomposeFin_zero e s).mp he.2⟩
          · intro he
            exact ⟨(invol_decomposeFin_zero e).mpr he.1,
              (fixes_decomposeFin_zero e s).mpr he.2⟩
        have hzero : (∑ e : Equiv.Perm (Fin k),
            (if IsRMinusAssociatedCyclePerm 2 (k + 1)
                (Equiv.Perm.decomposeFin.symm (0, e)) ∧
              ∀ j ∈ s, Equiv.Perm.decomposeFin.symm (0, e) j = j
              then weight x q (k + 1)
                (Equiv.Perm.decomposeFin.symm (0, e)) else 0)) =
            q * S x q k (drop0 s) :=
          calc _ = ∑ e : Equiv.Perm (Fin k),
                  (if IsRMinusAssociatedCyclePerm 2 k e ∧ ∀ i ∈ drop0 s, e i = i
                    then q * weight x q k e else 0) :=
                sum_if_congr_full _ _ _ _ hiff0
                  (fun e _ => weight_decomposeFin_zero x q e)
            _ = q * S x q k (drop0 s) := by rw [sum_if_mul]; rfl
        by_cases h0 : (0 : Fin (k + 1)) ∈ s
        · have hsucc : ∀ j : Fin k, (∑ e : Equiv.Perm (Fin k),
              (if IsRMinusAssociatedCyclePerm 2 (k + 1)
                  (Equiv.Perm.decomposeFin.symm (j.succ, e)) ∧
                ∀ t ∈ s, Equiv.Perm.decomposeFin.symm (j.succ, e) t = t
                then weight x q (k + 1)
                  (Equiv.Perm.decomposeFin.symm (j.succ, e)) else 0)) = 0 := by
            intro j
            have hfalse : ∀ e : Equiv.Perm (Fin k),
                ¬ (IsRMinusAssociatedCyclePerm 2 (k + 1)
                    (Equiv.Perm.decomposeFin.symm (j.succ, e)) ∧
                  ∀ t ∈ s, Equiv.Perm.decomposeFin.symm (j.succ, e) t = t) := by
              intro e he
              have hfix := he.2 0 h0
              rw [Equiv.Perm.decomposeFin_symm_apply_zero] at hfix
              exact Fin.succ_ne_zero j hfix
            simp only [hfalse, ↓reduceIte, Finset.sum_const_zero]
          rw [hzero]
          simp only [hsucc, Finset.sum_const_zero, add_zero]
          rw [hQk (drop0 s), card_drop0_of_mem s h0]
          have hcard : 1 ≤ s.card := Finset.card_pos.mpr ⟨0, h0⟩
          have hpow : q * q ^ (s.card - 1) = q ^ s.card := by
            rw [← pow_succ', Nat.sub_add_cancel hcard]
          have hsub : k - (s.card - 1) = k + 1 - s.card := by omega
          rw [hsub, ← mul_assoc, hpow]
        · have hsucc : ∀ j : Fin k, (∑ e : Equiv.Perm (Fin k),
              (if IsRMinusAssociatedCyclePerm 2 (k + 1)
                  (Equiv.Perm.decomposeFin.symm (j.succ, e)) ∧
                ∀ t ∈ s, Equiv.Perm.decomposeFin.symm (j.succ, e) t = t
                then weight x q (k + 1)
                  (Equiv.Perm.decomposeFin.symm (j.succ, e)) else 0)) =
              (if j.succ ∈ s then 0 else x * S x q k (insert j (drop0 s))) := by
            intro j
            by_cases hj : j.succ ∈ s
            · simp only [hj, ↓reduceIte]
              have hfalse : ∀ e : Equiv.Perm (Fin k),
                  ¬ (IsRMinusAssociatedCyclePerm 2 (k + 1)
                      (Equiv.Perm.decomposeFin.symm (j.succ, e)) ∧
                    ∀ t ∈ s, Equiv.Perm.decomposeFin.symm (j.succ, e) t = t) := by
                intro e he
                have hej : e j = j :=
                  ((invol_decomposeFin_succ j e).mp he.1).2
                exact not_fixes_decomposeFin_succ_of_mem j e hej s hj he.2
              simp only [hfalse, ↓reduceIte, Finset.sum_const_zero]
            · simp only [hj, ↓reduceIte]
              have hiff : ∀ e : Equiv.Perm (Fin k),
                  (IsRMinusAssociatedCyclePerm 2 (k + 1)
                      (Equiv.Perm.decomposeFin.symm (j.succ, e)) ∧
                    ∀ t ∈ s, Equiv.Perm.decomposeFin.symm (j.succ, e) t = t) ↔
                  (IsRMinusAssociatedCyclePerm 2 k e ∧
                    ∀ i ∈ insert j (drop0 s), e i = i) := by
                intro e
                constructor
                · intro he
                  obtain ⟨hinv_e, hej⟩ :=
                    (invol_decomposeFin_succ j e).mp he.1
                  exact ⟨hinv_e, (fixes_decomposeFin_succ j e hej s h0
                    hj).mp he.2⟩
                · intro he
                  have hej : e j = j := he.2 j (by simp)
                  exact ⟨(invol_decomposeFin_succ j e).mpr ⟨he.1, hej⟩,
                    (fixes_decomposeFin_succ j e hej s h0 hj).mpr he.2⟩
              calc _ = ∑ e : Equiv.Perm (Fin k),
                      (if IsRMinusAssociatedCyclePerm 2 k e ∧
                        ∀ i ∈ insert j (drop0 s), e i = i
                        then x * weight x q k e else 0) :=
                    sum_if_congr_full _ _ _ _ hiff
                      (fun e he => weight_decomposeFin_succ x q j e
                        (((invol_decomposeFin_succ j e).mp he.1).2))
                _ = x * S x q k (insert j (drop0 s)) := by rw [sum_if_mul]; rfl
          have hcard : (Finset.univ.filter
              (fun j : Fin k => j.succ ∉ s)).card = k - s.card := by
            rw [Finset.filter_not]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
            have hdrop : Finset.univ.filter (fun j : Fin k => j.succ ∈ s) =
                drop0 s := rfl
            rw [hdrop, card_drop0_of_notMem s h0, Finset.card_univ,
              Fintype.card_fin]
          have hS : ∀ j : Fin k, j.succ ∉ s →
              S x q k (insert j (drop0 s)) =
                q ^ (s.card + 1) * W x q (k - (s.card + 1)) := by
            intro j hj
            have h := hQk (insert j (drop0 s))
            have hmem : j ∉ drop0 s :=
              fun hmem => hj ((mem_drop0 s j).mp hmem)
            rw [Finset.card_insert_of_notMem hmem,
              card_drop0_of_notMem s h0] at h
            exact h
          rw [hzero]
          simp only [hsucc]
          rw [hQk (drop0 s), card_drop0_of_notMem s h0]
          have hsum : (∑ j : Fin k, (if j.succ ∈ s then (0 : R) else
              x * S x q k (insert j (drop0 s)))) =
              (k - s.card : ℕ) •
                (x * (q ^ (s.card + 1) * W x q (k - (s.card + 1)))) := by
            have hif : ∀ j : Fin k, (if j.succ ∈ s then (0 : R) else
                x * S x q k (insert j (drop0 s))) =
                (if j.succ ∉ s then x * S x q k (insert j (drop0 s)) else 0) := by
              intro j
              by_cases hj : j.succ ∈ s <;> simp [hj]
            simp only [hif, ← Finset.sum_filter]
            have hconst : ∀ j ∈ Finset.univ.filter
                (fun j : Fin k => j.succ ∉ s),
                x * S x q k (insert j (drop0 s)) =
                  x * (q ^ (s.card + 1) * W x q (k - (s.card + 1))) := by
              intro j hj
              rw [Finset.mem_filter] at hj
              rw [hS j hj.2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard]
          rw [hsum, nsmul_eq_mul]
          have hle : s.card ≤ k := by
            have hsub : s ⊆ Finset.univ.erase (0 : Fin (k + 1)) := by
              intro y hy
              simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              intro h
              apply h0
              rw [← h]
              exact hy
            have hcardle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin] at hcardle
            omega
          have hm : k + 1 - s.card = (k - s.card) + 1 := by omega
          have hWR := (ih (k - s.card) (by omega)).2
          rw [hm, hWR]
          have hm2 : k - (s.card + 1) = (k - s.card) - 1 := by omega
          rw [hm2, pow_succ]
          ring
    refine ⟨hQ, ?_⟩
    have hWunfold : W x q (n + 1) = (∑ τ : Equiv.Perm (Fin (n + 1)),
        (if IsRMinusAssociatedCyclePerm 2 (n + 1) τ
          then weight x q (n + 1) τ else 0)) := rfl
    rw [hWunfold]
    simp only [sum_decomposeFin, Fin.sum_univ_succ]
    have hzero : (∑ e : Equiv.Perm (Fin n),
        (if IsRMinusAssociatedCyclePerm 2 (n + 1)
            (Equiv.Perm.decomposeFin.symm (0, e))
          then weight x q (n + 1) (Equiv.Perm.decomposeFin.symm (0, e))
          else 0)) = q * W x q n :=
      calc _ = ∑ e : Equiv.Perm (Fin n),
              (if IsRMinusAssociatedCyclePerm 2 n e
                then q * weight x q n e else 0) :=
            sum_if_congr_full _ _ _ _ (fun e => invol_decomposeFin_zero e)
              (fun e _ => weight_decomposeFin_zero x q e)
        _ = q * W x q n := by rw [sum_if_mul]; rfl
    have hsucc : ∀ j : Fin n, (∑ e : Equiv.Perm (Fin n),
        (if IsRMinusAssociatedCyclePerm 2 (n + 1)
            (Equiv.Perm.decomposeFin.symm (j.succ, e))
          then weight x q (n + 1) (Equiv.Perm.decomposeFin.symm (j.succ, e))
          else 0)) = x * S x q n {j} := by
      intro j
      calc _ = ∑ e : Equiv.Perm (Fin n),
              (if IsRMinusAssociatedCyclePerm 2 n e ∧ e j = j
                then x * weight x q n e else 0) :=
            sum_if_congr_full _ _ _ _ (fun e => invol_decomposeFin_succ j e)
              (fun e he => weight_decomposeFin_succ x q j e
                (((invol_decomposeFin_succ j e).mp he).2))
        _ = x * S x q n {j} := by
            rw [sum_if_mul]
            congr 1
            refine sum_if_congr_full _ _ _ _ (fun e => ?_) (fun e _ => rfl)
            constructor
            · intro he
              refine ⟨he.1, fun k hk => ?_⟩
              rw [Finset.mem_singleton] at hk
              rw [hk]
              exact he.2
            · intro he
              exact ⟨he.1, he.2 j (Finset.mem_singleton_self j)⟩
    have hS : ∀ j : Fin n, S x q n {j} = q * W x q (n - 1) := by
      intro j
      have h := hQ {j}
      rw [Finset.card_singleton] at h
      simpa [pow_one] using h
    rw [hzero]
    simp only [hsucc, hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    ring

private theorem coeff_EGF {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R)
    (n : ℕ) :
    PowerSeries.coeff n
        (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) x q) =
      ((n.factorial : ℚ)⁻¹) • W x q n := by
  rw [coeff_permExcedanceCycleEGF]
  congr 1
  rw [Finset.sum_filter]
  rfl

private theorem coeff_derivative_EGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative
        (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) x q)) =
      ((n.factorial : ℚ)⁻¹) • W x q (n + 1) := by
  rw [PowerSeries.coeff_derivative, coeff_EGF]
  have hcast : ((n : R) + 1) = ((((n : ℕ) : ℚ) + 1)) • (1 : R) := by
    rw [Algebra.smul_def, mul_one, map_add, map_natCast, map_one]
  have h1 : ((((n : ℕ) : ℚ) + 1)) ≠ 0 := by positivity
  have hst : ((((n : ℕ) : ℚ) + 1)) * ((((n + 1).factorial : ℕ) : ℚ)⁻¹) =
      (((n.factorial : ℕ) : ℚ)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv_rev,
      mul_comm (((n.factorial : ℕ) : ℚ)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ h1, one_mul]
  rw [hcast, smul_mul_smul, mul_one, mul_comm, hst]

private theorem coeff_G_mul_zero {R : Type*} [CommRing R] (q x : R)
    (Y : PowerSeries R) :
    PowerSeries.coeff 0 ((PowerSeries.C q + PowerSeries.C (q * x) *
      PowerSeries.X) * Y) = q * PowerSeries.coeff 0 Y := by
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc,
    PowerSeries.coeff_C_mul]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem coeff_G_mul_succ {R : Type*} [CommRing R] (q x : R)
    (Y : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((PowerSeries.C q + PowerSeries.C (q * x) *
      PowerSeries.X) * Y) =
      q * PowerSeries.coeff (n + 1) Y +
        (q * x) * PowerSeries.coeff n Y := by
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

private theorem W_succ_smul {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R)
    (n : ℕ) :
    (((n + 1).factorial : ℚ)⁻¹) • W x q (n + 1 + 1) =
      q * ((((n + 1).factorial : ℚ)⁻¹) • W x q (n + 1)) +
        (q * x) * (((n.factorial : ℚ)⁻¹) • W x q n) := by
  have hWR := (key_induction x q (n + 1)).2
  rw [Nat.add_sub_cancel] at hWR
  have hcast : (((n + 1 : ℕ) : R)) = ((((n : ℕ) : ℚ) + 1)) • (1 : R) := by
    rw [Nat.cast_succ, Algebra.smul_def, mul_one, map_add, map_natCast,
      map_one]
  have h1 : ((((n : ℕ) : ℚ) + 1)) ≠ 0 := by positivity
  have hst : ((((n : ℕ) : ℚ) + 1)) * ((((n + 1).factorial : ℕ) : ℚ)⁻¹) =
      (((n.factorial : ℕ) : ℚ)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv_rev,
      mul_comm (((n.factorial : ℕ) : ℚ)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ h1, one_mul]
  rw [hWR, smul_add, ← Algebra.mul_smul_comm]
  congr 1
  rw [← Algebra.mul_smul_comm, mul_assoc, hcast, smul_mul_smul, one_mul,
    hst]
  ring

private theorem derivative_EGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) :
    PowerSeries.derivative
        (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) x q) =
      (PowerSeries.C q + PowerSeries.C (q * x) * PowerSeries.X) *
        permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) x q := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative_EGF]
  cases n with
  | zero =>
    rw [coeff_G_mul_zero, coeff_EGF]
    have hWR := (key_induction x q 0).2
    simpa using hWR
  | succ n =>
    rw [coeff_G_mul_succ, coeff_EGF, coeff_EGF]
    exact W_succ_smul x q n

private theorem derivative_inner {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) :
    PowerSeries.derivative
        (PowerSeries.C q * (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • x) *
          PowerSeries.X ^ 2)) =
      PowerSeries.C q + PowerSeries.C (q * x) * PowerSeries.X := by
  have hcx : ((2 : ℚ)⁻¹ • x) * 2 = x := by
    rw [mul_two, ← add_smul]
    have h2 : (2 : ℚ)⁻¹ + (2 : ℚ)⁻¹ = 1 := by norm_num
    rw [h2, one_smul]
  have hder : PowerSeries.derivative (PowerSeries.C q *
        (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • x) * PowerSeries.X ^ 2)) =
        PowerSeries.C q * (1 + PowerSeries.C (((2 : ℚ)⁻¹ • x) * 2) *
          PowerSeries.X) := by
    rw [Derivation.leibniz, PowerSeries.derivative_C]
    simp only [smul_eq_mul, mul_zero, add_zero]
    congr 1
    rw [map_add, PowerSeries.derivative_X,
      PowerSeries.derivative_C_mul_X_sq]
  rw [hder, hcx, map_mul]
  ring

private theorem hasSubst_inner {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) :
    PowerSeries.HasSubst (PowerSeries.C q *
      (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • x) * PowerSeries.X ^ 2)) := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  simp

private theorem derivative_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) :
    PowerSeries.derivative (PowerSeries.subst
        (PowerSeries.C q * (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • x) *
          PowerSeries.X ^ 2)) (PowerSeries.exp R)) =
      (PowerSeries.C q + PowerSeries.C (q * x) * PowerSeries.X) *
        PowerSeries.subst
          (PowerSeries.C q * (PowerSeries.X +
            PowerSeries.C ((2 : ℚ)⁻¹ • x) * PowerSeries.X ^ 2))
          (PowerSeries.exp R) := by
  rw [PowerSeries.derivative_subst (hasSubst_inner x q),
    PowerSeries.derivative_exp R, derivative_inner]
  exact mul_comm _ _

private theorem constantCoeff_EGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) :
    PowerSeries.constantCoeff
        (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) x q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_EGF, W_zero]
  simp

private theorem constantCoeff_subst_exp {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) :
    PowerSeries.constantCoeff (PowerSeries.subst
        (PowerSeries.C q * (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • x) *
          PowerSeries.X ^ 2)) (PowerSeries.exp R)) = 1 := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.C q *
      (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • x) * PowerSeries.X ^ 2)) =
      0 := by simp
  have h0' : MvPowerSeries.constantCoeff (PowerSeries.C q *
      (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • x) * PowerSeries.X ^ 2)) =
      0 := by
    rw [← PowerSeries.constantCoeff_eq]
    exact h0
  rw [PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0',
    PowerSeries.constantCoeff_exp]
  simp

private theorem unique_of_ode {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) {Y1 Y2 : PowerSeries R}
    (h1 : PowerSeries.derivative Y1 =
      (PowerSeries.C q + PowerSeries.C (q * x) * PowerSeries.X) * Y1)
    (h2 : PowerSeries.derivative Y2 =
      (PowerSeries.C q + PowerSeries.C (q * x) * PowerSeries.X) * Y2)
    (hc : PowerSeries.constantCoeff Y1 = PowerSeries.constantCoeff Y2) :
    Y1 = Y2 := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
    | succ k =>
      have hG : PowerSeries.coeff k
          ((PowerSeries.C q + PowerSeries.C (q * x) * PowerSeries.X) * Y1) =
          PowerSeries.coeff k
            ((PowerSeries.C q + PowerSeries.C (q * x) * PowerSeries.X) *
              Y2) := by
        cases k with
        | zero =>
          rw [coeff_G_mul_zero, coeff_G_mul_zero, ih 0 (by omega)]
        | succ j =>
          rw [coeff_G_mul_succ, coeff_G_mul_succ, ih (j + 1) (by omega),
            ih j (by omega)]
      have e1 := congrArg (PowerSeries.coeff k) h1
      have e2 := congrArg (PowerSeries.coeff k) h2
      rw [PowerSeries.coeff_derivative] at e1 e2
      rw [hG] at e1
      have hU : IsUnit ((k : R) + 1) := by
        have hUq : IsUnit ((((k : ℕ) : ℚ) + 1)) :=
          isUnit_iff_ne_zero.mpr (by positivity)
        have hmap := RingHom.isUnit_map (algebraMap ℚ R) hUq
        simpa [map_add, map_natCast, map_one] using hmap
      exact IsUnit.mul_right_cancel hU (e1.trans e2.symm)

end involutionEGF_q_eq_exp

open involutionEGF_q_eq_exp in
/-- **Excedance generating function of involutions.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and $x, q \in R$. For a permutation $\sigma$ write $e(\sigma)$ for the number
of $i$ with $\sigma(i) > i$ and $c(\sigma)$ for its number of cycles, fixed points included.
Summing over the involutions $\sigma$ of $\{0, \dots, n-1\}$ (permutations all of whose cycles
have length at most $2$), the following identity of formal power series in $u$ over $R$ holds:
$$\sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} \frac{u^n}{n!} = \exp(q(u + x u^2/2)).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 39 (`jis-2025-25.5.7-cor-39`). -/
public theorem involutionEGF_q_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) x q =
      PowerSeries.subst
        (PowerSeries.C q * (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • x) * PowerSeries.X ^ 2))
        (PowerSeries.exp R) := by
  exact unique_of_ode x q (derivative_EGF x q) (derivative_subst_exp x q)
    ((constantCoeff_EGF x q).trans (constantCoeff_subst_exp x q).symm)

end MetaMathlibExt
