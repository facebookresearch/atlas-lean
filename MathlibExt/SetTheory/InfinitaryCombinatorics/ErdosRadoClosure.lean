/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Order.Iterate
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Closure sets for the Erdős–Rado argument

For each small set `C`, partition the points outside `C` by the colours they give to
one-point extensions of the `n`-element subsets of `C`. We close a seed under a choice
of one representative of every realised profile, for all small subsets at once.
-/

open Cardinal Order Set

namespace MetaMathlibExt

universe u

-- A set-valued operation on subsets of size at most μ need not be monotone.
-- At each stage we apply it to *all* small subsets of the union of the earlier stages.
private theorem exists_closed_under_small_subsets {X : Type u} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hX : 2 ^ μ ≤ #X) (R : {C : Set X // #C ≤ μ} → Set X)
    (hR : ∀ C, #(R C) ≤ 2 ^ μ) :
    ∃ A : Set X, #A = 2 ^ μ ∧ ∀ C, C.val ⊆ A → R C ⊆ A := by
  obtain ⟨seed, hseed⟩ := le_mk_iff_exists_set.mp hX
  have hinf := hμ.trans (cantor μ).le
  have bound {I : Type u} (t : I → Set X) (hI : #I ≤ 2 ^ μ) (ht : ∀ i, #(t i) ≤ 2 ^ μ) :
      #(⋃ i, t i) ≤ 2 ^ μ :=
    (mk_iUnion_le t).trans (mul_le_of_le hinf hI (ciSup_le' ht))
  let expand (S : Set X) := seed ∪ ⋃ C : {C : Set X // C ⊆ S ∧ #C ≤ μ}, R ⟨C.val, C.property.2⟩
  have hexpand (S : Set X) (hS : #S ≤ 2 ^ μ) : #(expand S) ≤ 2 ^ μ := by
    apply (mk_union_le _ _).trans (add_le_of_le hinf hseed.le ?_)
    refine bound _ ?_ (fun _ ↦ hR _)
    apply (mk_bounded_subset_le S μ).trans
    apply (power_le_power_right (max_le hS hinf)).trans
    rw [← power_mul, mul_eq_self hμ]
  let J := (succ μ).ord.ToType
  have hJ : #J ≤ 2 ^ μ := by simpa [J] using succ_le_of_lt (cantor μ)
  have hcof : μ < cof J := by
    rw [Ordinal.cof_toType, (isRegular_succ hμ).cof_ord]
    exact lt_succ μ
  let step (i : J) (p : ∀ j : J, j < i → Set X) := expand (⋃ j : Iio i, p j.val j.property)
  let stage : J → Set X := wellFounded_lt.fix step
  have hstage (i : J) : stage i = expand (⋃ j : Iio i, stage j.val) := by
    change wellFounded_lt.fix step i = _
    rw [WellFounded.fix_eq]
  have hsize (i : J) : #(stage i) ≤ 2 ^ μ := by
    induction i using WellFoundedLT.induction with | ind i ih
    rw [hstage]
    exact hexpand _ (bound _ ((mk_set_le _).trans hJ) fun j ↦ ih j.val j.property)
  refine ⟨⋃ i, stage i, le_antisymm (bound stage hJ hsize) ?_, ?_⟩
  · obtain ⟨i⟩ := cof_ne_zero_iff.mp ((aleph0_pos.trans_le hμ).trans hcof).ne'
    apply hseed.ge.trans (mk_le_mk_of_subset ?_)
    apply subset_trans _ (subset_iUnion stage i)
    rw [hstage]
    exact subset_union_left
  · intro C hC
    -- By regularity, one index strictly exceeds all the chosen indices for points of C.
    choose idx hidx using fun x : C.val ↦ mem_iUnion.mp (hC x.property)
    have hsmall : #(range idx) < cof J := (mk_range_le.trans C.property).trans_lt hcof
    obtain ⟨i, hi⟩ := not_isCofinal_iff.mp (fun h ↦ hsmall.not_ge (cof_le h))
    have hsub : C.val ⊆ ⋃ j : Iio i, stage j.val := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨idx ⟨x, hx⟩, hi _ (mem_range_self _)⟩, hidx ⟨x, hx⟩⟩
    apply subset_trans _ (subset_iUnion stage i)
    rw [hstage]
    intro x hx
    exact Or.inr (mem_iUnion.mpr ⟨⟨C.val, hsub, C.property⟩, hx⟩)

/-- **Closure under one-point colour profiles.** Let `μ` be infinite, `X` and `Y` types
in the same universe with `|Y| ≤ 2^μ ≤ |X|`, and `n` any natural number, including zero.
For every `Y`-colouring `f` of the `(n+1)`-element subsets of `X` there is a subset `A` of
size `2^μ` with the following property. Given `C ⊆ A` of size at most `μ` and `u ∈ X \ C`,
one can choose `v ∈ A \ C` so that `f(s ∪ {u}) = f(s ∪ {v})` for every `n`-element subset
`s` of `C` simultaneously.

Source: Generalisation derived here from the construction in the ATLAS roadmap,
*Erdős–Rado closure set*, proof discussion. -/
public theorem exists_erdosRado_closure_of_le {X Y : Type u} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hX : 2 ^ μ ≤ #X) (hY : #Y ≤ 2 ^ μ) {n : ℕ}
    (f : {s : Set X // #s = (n : Cardinal) + 1} → Y) :
    ∃ A : Set X, #A = 2 ^ μ ∧ ∀ C ⊆ A, #C ≤ μ → ∀ u (hu : u ∉ C),
      ∃ v, ∃ hv : v ∈ A \ C, ∀ s : {s : Set X // #s = (n : Cardinal)}, ∀ hs : s.val ⊆ C,
        f ⟨insert u s.val, by rw [mk_insert (notMem_subset hs hu), s.property]⟩ =
        f ⟨insert v s.val, by rw [mk_insert (notMem_subset hs hv.2), s.property]⟩ := by
  let small := {C : Set X // #C ≤ μ}
  let parts (C : small) := {s : Set X // s ⊆ C.val ∧ #s = (n : Cardinal)}
  let profile (C : small) (u : (C.valᶜ : Set X)) (s : parts C) :=
    f ⟨insert u.val s.val, by rw [mk_insert (notMem_subset s.property.1 u.property), s.property.2]⟩
  -- Splitting the range chooses representatives outside C, even for the empty profile.
  let R (C : small) := range fun p : range (profile C) ↦ (rangeSplitting (profile C) p).val
  have hR (C : small) : #(R C) ≤ 2 ^ μ := by
    have hparts : #(parts C) ≤ μ := by
      calc
        _ ≤ #{s : Set X // s ⊆ C.val ∧ #s ≤ (n : Cardinal)} :=
          mk_subtype_le_of_subset fun _ hs ↦ ⟨hs.1, hs.2.le⟩
        _ ≤ max #C.val ℵ₀ ^ (n : Cardinal) := mk_bounded_subset_le _ _
        _ ≤ μ ^ (n : Cardinal) := power_le_power_right (max_le C.property hμ)
        _ ≤ μ := power_nat_le hμ
    refine mk_range_le.trans ((mk_set_le _).trans ?_)
    rw [← power_def]
    apply (power_le_power_right hY).trans
    apply (power_le_power_left (power_pos μ zero_lt_two).ne' hparts).trans
    rw [← power_mul, mul_eq_self hμ]
  obtain ⟨A, hA, hclosed⟩ := exists_closed_under_small_subsets hμ hX R hR
  refine ⟨A, hA, fun C hCA hC u hu ↦ ?_⟩
  let D : small := ⟨C, hC⟩
  let p := rangeFactorization (profile D) ⟨u, hu⟩
  let v := rangeSplitting (profile D) p
  refine ⟨v.val, ⟨hclosed D hCA ⟨p, rfl⟩, v.property⟩, fun s hs ↦ ?_⟩
  exact congrFun (apply_rangeSplitting (profile D) p).symm ⟨s.val, hs, s.property⟩

/-- **Erdős–Rado closure set.** For an infinite cardinal `κ`, put `E₀ = κ` and
`Eₘ₊₁ = 2 ^ Eₘ`. For a positive natural number `n`, let `X` be the ordinals below the
initial ordinal of the successor cardinal of `Eₙ`. Every `κ`-colouring `f` of the
`(n+1)`-element subsets of `X` admits a set `A ⊆ X` of size `Eₙ` such that for every
`C ⊆ A` of size `Eₙ₋₁` and every `u ∈ X \ C`, there is a `v ∈ A \ C` with
`f(s ∪ {u}) = f(s ∪ {v})` for all `n`-element subsets `s` of `C`.

Source: ATLAS roadmap, *Erdős–Rado closure set*, statement and proof discussion, citing
J. D. Monk, *Notes on Set Theory*, July 22, 2024, Chapter 24, Theorem 24.7, claim (1)
of the proof, p. 450 (not read; unverified). -/
public theorem exists_erdosRado_closure {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {n : ℕ} (hn : 0 < n) :
    let E (m : ℕ) := (fun ρ : Cardinal.{u} ↦ 2 ^ ρ)^[m] κ
    let X := (succ (E n)).ord.ToType
    ∀ f : {s : Set X // #s = (n : Cardinal) + 1} → κ.ord.ToType,
      ∃ A : Set X, #A = E n ∧ ∀ C ⊆ A, #C = E (n - 1) → ∀ u (hu : u ∉ C),
        ∃ v, ∃ hv : v ∈ A \ C, ∀ s : {s : Set X // #s = (n : Cardinal)}, ∀ hs : s.val ⊆ C,
          f ⟨insert u s.val, by rw [mk_insert (notMem_subset hs hu), s.property]⟩ =
          f ⟨insert v s.val, by rw [mk_insert (notMem_subset hs hv.2), s.property]⟩ := by
  intro E X f
  have hle : κ ≤ E (n - 1) := Function.id_le_iterate_of_id_le
    (f := fun ρ : Cardinal.{u} ↦ 2 ^ ρ) (fun ρ ↦ (cantor ρ).le) _ κ
  have hpow : E n = 2 ^ E (n - 1) :=
    (congrArg E (Nat.sub_add_cancel hn).symm).trans
      (Function.iterate_succ_apply' (fun ρ : Cardinal.{u} ↦ 2 ^ ρ) _ κ)
  have hX : 2 ^ E (n - 1) ≤ #X := by
    rw [mk_ord_toType, ← hpow]
    exact le_succ _
  have hY := (mk_ord_toType κ).le.trans (hle.trans (cantor _).le)
  obtain ⟨A, hA, h⟩ := exists_erdosRado_closure_of_le (hκ.trans hle) hX hY f
  exact ⟨A, hA.trans hpow.symm, fun C hCA hC ↦ h C hCA hC.le⟩

end MetaMathlibExt
