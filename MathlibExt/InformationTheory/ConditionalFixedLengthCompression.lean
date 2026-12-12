/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Compression with side information at both terminals.** Let $Y$ have law $p$ on a finite
alphabet and let $X$ be drawn from the channel $W(\cdot\mid Y)$ on a finite alphabet.
If both ends observe $Y$, a single $k$-bit coding policy attains the smallest error separately
for every value of $Y$.
Its average error lies between the two conditional-surprisal tails with thresholds
$k+\tau$ and $k-\tau$, up to $2^{-\tau}$, for each positive $\tau$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §11.4, Theorem 11.10 and the preceding conditional optimization identity,
pp. 221–222. Finite alphabets. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem conditional_fixed_length_compression {Y X : Type*} [Fintype Y] [Fintype X]
    [DecidableEq X] (p : Y → ℝ) (W : Y → X → ℝ) (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hw : ∀ y x, 0 ≤ W y x) (hw1 : ∀ y, ∑ x, W y x = 1) (k : ℕ) :
    let N := 2^k
    let row := fun y (C : (X → Fin N) × (Fin N → Option X)) =>
      ∑ x, if C.2 (C.1 x) = some x then 0 else W y x
    ∃ C : Y → (X → Fin N) × (Fin N → Option X), (∀ y c, row y (C y) ≤ row y c) ∧
      ∀ τ : ℝ, 0 < τ →
        let s := (2:ℝ)^(-τ)
        let E := ∑ y, p y * row y (C y)
        (∑ y, p y * ∑ x, if W y x < s / N then W y x else 0) - s ≤ E ∧
          E ≤ (∑ y, p y * ∑ x, if W y x < (2:ℝ)^τ / N then W y x else 0) + s := by
  classical
  intro N row
  have hn : 0 < N := by dsimp [N]; positivity
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hn
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  have opt (y : Y) := exists_min_image (univ : Finset ((X → Fin N) × (Fin N → Option X)))
    (row y) univ_nonempty
  choose C _ best using opt
  refine ⟨C,fun y c => best y c (mem_univ c),?_⟩; intro τ hτ s E
  have hs : 0 ≤ s := (rpow_nonneg (by norm_num) _)
  have lower (y) : (∑ x, if W y x < s / N then W y x else 0) ≤ row y (C y) + s := by
    let c := C y
    let S := univ.filter fun x => c.2 (c.1 x) = some x ∧ W y x < s/N
    have inj : (S : Set X).InjOn c.1 := by
      intro a ha b hb h; exact Option.some.inj (((mem_filter.mp ha).2.1).symm.trans
        ((congrArg c.2 h).trans (mem_filter.mp hb).2.1))
    have hc : S.card ≤ N := (card_le_card_of_injOn c.1 (t := univ) (fun _ _ => mem_univ _)
      inj).trans_eq (card_univ.trans (Fintype.card_fin N))
    have sm : ∑ x ∈ S, W y x ≤ s := calc
      _ ≤ ∑ _x ∈ S, s/(N:ℝ) := sum_le_sum fun x hx => (mem_filter.mp hx).2.2.le
      _ = S.card*(s/N) := by simp [nsmul_eq_mul]
      _ ≤ N*(s/N) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (div_nonneg hs hN.le)
      _ = _ := by field_simp
    apply le_trans _ (add_le_add le_rfl sm); rw [sum_filter]
    change _ ≤ (∑ x, if c.2 (c.1 x) = some x then 0 else W y x) + _
    rw [← sum_add_distrib]; apply sum_le_sum; intro x _; split_ifs <;> simp_all
  have upper (y) : row y (C y) ≤ ∑ x, if W y x < (2:ℝ)^τ/N then W y x else 0 := by
    let S := univ.filter fun x => (2:ℝ)^τ/N ≤ W y x
    have h1 : 1 ≤ (2:ℝ)^τ := one_le_rpow (by norm_num) hτ.le
    have hcnt : S.card ≤ N := by
      have H : ∑ _x ∈ S, 1/(N:ℝ) ≤ ∑ x, W y x := calc
        _ ≤ ∑ x ∈ S, W y x := sum_le_sum fun x hx =>
          (div_le_div_of_nonneg_right h1 hN.le).trans (mem_filter.mp hx).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hw y x
      rw [hw1, sum_const,nsmul_eq_mul,mul_one_div,div_le_one hN] at H; exact_mod_cast H
    let e : S ↪ Fin N := Classical.choice
      (Function.Embedding.nonempty_of_card_le (by simpa using hcnt))
    let f := fun x : X => if h : x ∈ S then e ⟨x,h⟩ else ⟨0,hn⟩
    let g := fun j : Fin N => if h : ∃ z : S, e z = j then some h.choose.val else none
    apply (best y (f,g) (mem_univ _)).trans; apply sum_le_sum; intro x _
    by_cases hx : x ∈ S
    · have he : ∃ z : S, e z = f x := ⟨⟨x,hx⟩,by simp [f,hx]⟩
      have hit : g (f x) = some x := by
        simp only [g,dite_eq_left he]; apply congrArg some
        have eq : he.choose = (⟨x,hx⟩ : S) := e.injective (he.choose_spec.trans (by simp [f,hx]))
        exact congrArg Subtype.val eq
      simp [hit,not_lt.mpr (mem_filter.mp hx).2]
    · have hl : W y x < (2:ℝ)^τ/N := by simpa [S] using hx
      simp [hl]; split <;> simp [hw]
  constructor
  · apply sub_le_iff_le_add.mpr
    calc _ ≤ ∑ y, p y * (row y (C y)+s) := sum_le_sum fun y _ =>
           mul_le_mul_of_nonneg_left (lower _) (hp _)
         _ = _ := by simp [E,mul_add,sum_add_distrib,← sum_mul,hp1]
  · exact (sum_le_sum fun y (_ : y ∈ univ) => mul_le_mul_of_nonneg_left (upper y) (hp y)).trans
      (le_add_of_nonneg_right hs)

end InformationTheory
