/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Periodicity of exact multiple tilings of the integers

A nonempty finite family of integer offsets with constant translate count forces the translation
set to be periodic. The proof is adapted from the repository's formalization of Melvyn B.
Nathanson, *Linear forms and complementing sets of integers* (2008), arXiv:0801.0001v1 [math.NT].
-/

open scoped BigOperators

private lemma sum_endpoint_eq {α : Type*} [Fintype α] (p q : α → ℕ)
    (a b : ℕ) (i₀ : α) (hp : p i₀ = a) (hq : q i₀ = b)
    (hterms : ∀ i, p i = q i ∨ (p i = a ∧ q i = b))
    (hsum : ∑ i, p i = ∑ i, q i) : a = b := by
  rcases le_total a b with hab | hba
  · have hle : ∀ i ∈ (Finset.univ : Finset α), p i ≤ q i := by
      intro i _
      rcases hterms i with heq | ⟨hpi, hqi⟩
      · exact heq.le
      · simpa only [hpi, hqi] using hab
    have hi := (Finset.sum_eq_sum_iff_of_le hle).mp hsum i₀ (Finset.mem_univ i₀)
    simpa only [hp, hq] using hi
  · have hle : ∀ i ∈ (Finset.univ : Finset α), q i ≤ p i := by
      intro i _
      rcases hterms i with heq | ⟨hpi, hqi⟩
      · exact heq.symm.le
      · simpa only [hpi, hqi] using hba
    have hi := (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm i₀ (Finset.mem_univ i₀)
    simpa only [hp, hq] using hi.symm

private lemma all_of_window (P : ℤ → Prop) (d : ℕ) (j : ℤ)
    (hleft : ∀ n : ℤ, (∀ k : ℤ, n - d ≤ k → k < n → P k) → P n)
    (hright : ∀ n : ℤ, (∀ k : ℤ, n < k → k ≤ n + d → P k) → P n)
    (hinit : ∀ n : ℤ, j ≤ n → n < j + d → P n) : ∀ n, P n := by
  have hexpand : ∀ r : ℕ, ∀ n : ℤ,
      j - r ≤ n → n < j + d + r → P n := by
    intro r
    induction r with
    | zero =>
        intro n hn₁ hn₂
        apply hinit n <;> omega
    | succ r ih =>
        intro n hn₁ hn₂
        by_cases hlo : n < j - r
        · apply hright n
          intro k hk₁ hk₂
          apply ih k <;> omega
        · by_cases hhi : n < j + d + r
          · exact ih n (by omega) hhi
          · apply hleft n
            intro k hk₁ hk₂
            apply ih k <;> omega
  intro n
  apply hexpand ((n - j).toNat + (j - n).toNat + 1) n <;> omega

private lemma convolution_window_unique {α : Type*} [Fintype α]
    (f : α → ℤ) (a₀ a₁ : α) (d : ℕ)
    (hlo : ∀ a, f a₀ ≤ f a) (hhi : ∀ a, f a ≤ f a₁)
    (hd : f a₁ - f a₀ = (d : ℤ))
    (s r : ℤ → ℕ)
    (hsum : ∀ n : ℤ, (∑ a, s (n - f a)) = ∑ a, r (n - f a))
    (j : ℤ) (hinit : ∀ n : ℤ, j ≤ n → n < j + d → s n = r n) :
    ∀ n, s n = r n := by
  apply all_of_window (fun n ↦ s n = r n) d j _ _ hinit
  · intro n hprev
    apply sum_endpoint_eq (fun a ↦ s (n + f a₀ - f a))
      (fun a ↦ r (n + f a₀ - f a)) (s n) (r n) a₀
    · simp
    · simp
    · intro a
      by_cases heq : f a = f a₀
      · right
        simp [heq]
      · left
        apply hprev
        · have := hhi a
          omega
        · have := hlo a
          omega
    · exact hsum (n + f a₀)
  · intro n hnext
    apply sum_endpoint_eq (fun a ↦ s (n + f a₁ - f a))
      (fun a ↦ r (n + f a₁ - f a)) (s n) (r n) a₁
    · simp
    · simp
    · intro a
      by_cases heq : f a = f a₁
      · right
        simp [heq]
      · left
        apply hnext
        · have := hhi a
          omega
        · have := hlo a
          omega
    · exact hsum (n + f a₁)

open Classical in
/-- If every integer is covered exactly `t` times by a nonempty finite indexed family of
translates of `C`, then the indicator of `C` has a positive integer period.
Repeated offsets count with their multiplicity. -/
public theorem Set.exists_pos_periodic_indicator_of_sum_sub_eq {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℤ) (C : Set ℤ) (t : ℕ)
    (ht : ∀ n : ℤ, (∑ a : α, C.indicator (fun _ ↦ (1 : ℕ)) (n - f a)) = t) :
    ∃ m : ℤ, 0 < m ∧ Function.Periodic (C.indicator (fun _ ↦ (1 : ℕ))) m := by
  classical
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image (Finset.univ : Finset α) f
    Finset.univ_nonempty
  obtain ⟨a₁, _, ha₁⟩ := Finset.exists_max_image (Finset.univ : Finset α) f
    Finset.univ_nonempty
  have hlo (a : α) : f a₀ ≤ f a := ha₀ a (Finset.mem_univ a)
  have hhi (a : α) : f a ≤ f a₁ := ha₁ a (Finset.mem_univ a)
  let d := (f a₁ - f a₀).toNat
  have hd : f a₁ - f a₀ = (d : ℤ) := by
    exact (Int.toNat_of_nonneg (sub_nonneg.mpr (hlo a₁))).symm
  let c := C.indicator (fun _ ↦ (1 : ℕ))
  let block : ℤ → Set (Fin d) := fun j ↦ {k | j + (k.val : ℤ) ∈ C}
  have hrepeat : ∃ x y : ℤ, x < y ∧ block x = block y := by
    obtain ⟨x, y, hne, hxy⟩ := Finite.exists_ne_map_eq_of_infinite block
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨x, y, hlt, hxy⟩
    · exact ⟨y, x, hlt, hxy.symm⟩
  obtain ⟨x, y, hxy, hblocks⟩ := hrepeat
  let m := y - x
  have hm : 0 < m := sub_pos.mpr hxy
  refine ⟨m, hm, ?_⟩
  have hsum (n : ℤ) : (∑ a, c (n - f a)) = ∑ a, c ((n - f a) + m) := by
    calc
      (∑ a, c (n - f a)) = t := ht n
      _ = ∑ a, c (n + m - f a) := (ht (n + m)).symm
      _ = ∑ a, c ((n - f a) + m) := by
        apply Finset.sum_congr rfl
        intro a _
        congr 1
        omega
  have hinit : ∀ n : ℤ, x ≤ n → n < x + d → c n = c (n + m) := by
    intro n hn₁ hn₂
    have hk : (n - x).toNat < d := by omega
    have heq := Set.ext_iff.mp hblocks (⟨(n - x).toNat, hk⟩ : Fin d)
    have hx : x + ((n - x).toNat : ℤ) = n := by omega
    have hy : y + ((n - x).toNat : ℤ) = n + m := by
      dsimp [m]
      omega
    have hmem : n ∈ C ↔ n + m ∈ C := by
      simpa only [block, Set.mem_ofPred_eq, hx, hy] using heq
    simp only [c, Set.indicator_apply, hmem]
  have hall := convolution_window_unique f a₀ a₁ d hlo hhi hd
    c (fun n ↦ c (n + m)) hsum x hinit
  exact fun n ↦ (hall n).symm

/-- If a nonzero multiset of integer offsets gives exactly `t` translates covering each integer,
then the indicator of the translation set has a positive integer period. -/
public theorem Set.exists_pos_periodic_indicator_of_multiset_sum_sub_eq
    (A : Multiset ℤ) (hA : A ≠ 0) (C : Set ℤ) (t : ℕ)
    (ht : ∀ n : ℤ, (A.map (fun a ↦ C.indicator (fun _ ↦ (1 : ℕ)) (n - a))).sum = t) :
    ∃ m : ℤ, 0 < m ∧ Function.Periodic (C.indicator (fun _ ↦ (1 : ℕ))) m := by
  induction A using Quotient.inductionOn with
  | _ l =>
    have hl : l ≠ [] := fun h ↦ hA ((Multiset.coe_eq_zero l).mpr h)
    let _ : Nonempty (Fin l.length) := ⟨⟨0, List.length_pos_iff.mpr hl⟩⟩
    apply C.exists_pos_periodic_indicator_of_sum_sub_eq (f := fun i : Fin l.length ↦ l[i.val]) (t := t)
    intro n
    rw [← Fin.sum_ofFn, List.ofFn_getElem_eq_map l (fun a ↦ C.indicator (fun _ ↦ (1 : ℕ)) (n - a))]
    have h : ((l : Multiset ℤ).map (fun a ↦ C.indicator (fun _ ↦ (1 : ℕ)) (n - a))).sum = t := ht n
    simpa only [Multiset.map_coe, Multiset.sum_coe] using h
