/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ReducedAntiPalindromicGeneratingFunction
import Mathlib.Tactic.Ring

/-!
# Generating function of anti-palindromic compositions

Sorting each mirror pair into descending order gives a reduced anti-palindromic composition.
Each pair has two independent orientations; an odd middle part needs no choice.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Anti-palindromic compositions.** For natural numbers $n$ and $m$, the number of
anti-palindromic compositions of $n$ with $m$ parts: sequences $(c_1, \dots, c_m)$ of positive
integers with $c_1 + \dots + c_m = n$ and $c_i \ne c_{m+1-i}$ for every $i$ with
$2i \ne m + 1$. That is, each part differs from the part in the mirror position, except the
middle part when $m$ is odd.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Section 2.1 (definition of anti-palindromic
compositions, after Andrews, Just, and Simay). -/
def antiPalindromicCompositionCount (n m : ℕ) : ℕ :=
  ((Finset.Nat.antidiagonalTuple m n).filter fun c =>
    (∀ i, 0 < c i) ∧ ∀ i j : Fin m, (i : ℕ) + j + 1 = m → i ≠ j → c i ≠ c j).card

end

namespace AntiPalindromicGeneratingFunction

private theorem rev_eq_of_sum {m : ℕ} {i j : Fin m} (h : (i : ℕ) + j + 1 = m) :
    i.rev = j := by
  apply Fin.ext
  have hi := i.isLt
  simp only [Fin.val_rev]
  omega

private theorem sum_rev {m : ℕ} (i : Fin m) : (i : ℕ) + (i.rev : ℕ) + 1 = m := by
  have hi := i.isLt
  simp only [Fin.val_rev]
  omega

-- A noncentral position is indexed by the smaller position in its pair.
private def pairIndex {m : ℕ} (i : Fin m) (h : i ≠ i.rev) : Fin (m / 2) :=
  ⟨min (i : ℕ) (i.rev : ℕ), by
    have hs := sum_rev i
    have hn : (i : ℕ) ≠ (i.rev : ℕ) := fun he ↦ h (Fin.ext he)
    omega⟩

private theorem pairIndex_rev {m : ℕ} (i : Fin m) (h : i ≠ i.rev) (hr : i.rev ≠ i.rev.rev) :
    pairIndex i.rev hr = pairIndex i h := by
  apply Fin.ext
  simp [pairIndex, min_comm]

private abbrev left {m : ℕ} (p : Fin (m / 2)) : Fin m := Fin.castLE (Nat.div_le_self m 2) p

private theorem left_lt_rev {m : ℕ} (p : Fin (m / 2)) : left p < (left p).rev := by
  have hp := p.isLt
  have hs := sum_rev (left p)
  change (p : ℕ) + ((left p).rev : ℕ) + 1 = m at hs
  change (p : ℕ) < ((left p).rev : ℕ)
  omega

private theorem left_pairIndex {m : ℕ} {i : Fin m} (h : i < i.rev) :
    left (pairIndex i h.ne) = i := by
  apply Fin.ext
  exact min_eq_left (Fin.le_def.mp h.le)

private theorem pairIndex_left {m : ℕ} (p : Fin (m / 2)) :
    pairIndex (left p) (left_lt_rev p).ne = p := by
  apply Fin.ext
  exact min_eq_left (Fin.le_def.mp (left_lt_rev p).le)

private def flip {m : ℕ} (a : Fin (m / 2) → Bool) (i : Fin m) : Fin m :=
  if h : i = i.rev then i else if a (pairIndex i h) then i.rev else i

private theorem flip_pair {m : ℕ} (a : Fin (m / 2) → Bool) (i : Fin m) (h : i ≠ i.rev) :
    flip a i = (if a (pairIndex i h) then i.rev else i) ∧
      flip a i.rev = (if a (pairIndex i h) then i else i.rev) := by
  have hr : i.rev ≠ i.rev.rev := by simpa [eq_comm] using h
  constructor
  · rw [flip, dite_eq_right h]
  · rw [flip, dite_eq_right hr, pairIndex_rev i h hr, Fin.rev_rev]

private theorem flip_involutive {m : ℕ} (a : Fin (m / 2) → Bool) :
    Function.Involutive (flip a) := by
  intro i
  by_cases h : i = i.rev
  · have hi : flip a i = i := dite_eq_left h
    rw [hi, hi]
  · obtain ⟨hi, hr⟩ := flip_pair a i h
    cases ha : a (pairIndex i h)
    · have hi₀ : flip a i = i := by simpa [ha] using hi
      rw [hi₀, hi₀]
    · have hi₁ : flip a i = i.rev := by simpa [ha] using hi
      have hr₁ : flip a i.rev = i := by simpa [ha] using hr
      rw [hi₁, hr₁]

private def flipPerm {m : ℕ} (a : Fin (m / 2) → Bool) : Equiv.Perm (Fin m) where
  toFun := flip a
  invFun := flip a
  left_inv := flip_involutive a
  right_inv := flip_involutive a

private def orientation {m : ℕ} (c : Fin m → ℕ) (p : Fin (m / 2)) : Bool :=
  decide (c (left p) < c (left p).rev)

private abbrev apart {m : ℕ} (c : Fin m → ℕ) :=
  ∀ i j : Fin m, (i : ℕ) + j + 1 = m → i ≠ j → c i ≠ c j

private abbrev reduced {m : ℕ} (c : Fin m → ℕ) :=
  ∀ i j : Fin m, (i : ℕ) + j + 1 = m → i < j → c j < c i

private theorem flip_reduced {m : ℕ} {c : Fin m → ℕ} (hc : apart c) :
    reduced (c ∘ flip (orientation c)) := by
  intro i j hs hij
  obtain rfl := rev_eq_of_sum hs
  obtain ⟨hi, hj⟩ := flip_pair (orientation c) i hij.ne
  have hne := hc i i.rev hs hij.ne
  rw [Function.comp_apply, Function.comp_apply, hi, hj]
  simp only [orientation, left_pairIndex hij, decide_eq_true_eq]
  split_ifs <;> omega

private theorem flip_apart {m : ℕ} {c : Fin m → ℕ} (hc : reduced c) (a : Fin (m / 2) → Bool) :
    apart (c ∘ flip a) := by
  intro i j hs hij
  obtain rfl := rev_eq_of_sum hs
  have hne : c i ≠ c i.rev := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hc i i.rev hs h).ne'
    · exact (hc i.rev i (by omega) h).ne
  obtain ⟨hi, hj⟩ := flip_pair a i hij
  rw [Function.comp_apply, Function.comp_apply, hi, hj]
  split_ifs
  · exact hne.symm
  · exact hne

private theorem orientation_flip {m : ℕ} {c : Fin m → ℕ} (hc : reduced c)
    (a : Fin (m / 2) → Bool) : orientation (c ∘ flip a) = a := by
  funext p
  have hlt := left_lt_rev p
  have h := hc (left p) (left p).rev (sum_rev _) hlt
  obtain ⟨hi, hj⟩ := flip_pair a (left p) hlt.ne
  rw [pairIndex_left p] at hi hj
  simp only [orientation, Function.comp_apply, hi, hj]
  cases a p <;> simp [h, h.not_gt]

-- The two maps sort and then record the orientation, and flip the recorded pairs back.
private theorem count_eq (n m : ℕ) :
    antiPalindromicCompositionCount n m =
      2 ^ (m / 2) * reducedAntiPalindromicCompositionCount n m := by
  classical
  have hchoices : (Finset.univ : Finset (Fin (m / 2) → Bool)).card = 2 ^ (m / 2) := by
    simp
  unfold antiPalindromicCompositionCount reducedAntiPalindromicCompositionCount
  rw [mul_comm (2 ^ (m / 2)), ← hchoices, ← Finset.card_product]
  apply Finset.card_nbij' (fun c ↦ (c ∘ flip (orientation c), orientation c))
    (fun p ↦ p.1 ∘ flip p.2)
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
      Finset.mem_product, Finset.mem_univ, and_true] at hc ⊢
    exact ⟨(Equiv.sum_comp (flipPerm (orientation c)) c).trans hc.1,
      fun i ↦ hc.2.1 _, flip_reduced hc.2.2⟩
  · rintro ⟨c, a⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
      Finset.mem_product, Finset.mem_univ, and_true] at hc ⊢
    exact ⟨(Equiv.sum_comp (flipPerm a) c).trans hc.1, fun i ↦ hc.2.1 _, flip_apart hc.2.2 a⟩
  · intro c _
    funext i
    exact congrArg c (flip_involutive (orientation c) i)
  · rintro ⟨c, a⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
      Finset.mem_product, Finset.mem_univ, and_true] at hc
    dsimp only
    rw [orientation_flip hc.2.2 a]
    congr 1
    funext i
    exact congrArg c (flip_involutive a i)

noncomputable section

open PowerSeries

-- The coefficient of y^m, viewed as a series in x.
private def slice (m : ℕ) : PowerSeries (Polynomial ℤ) →+ PowerSeries ℤ where
  toFun F := mk fun n ↦ (coeff n F).coeff m
  map_zero' := by ext; simp
  map_add' F G := by ext; simp

private theorem coeff_slice (m n : ℕ) (F : PowerSeries (Polynomial ℤ)) :
    coeff n (slice m F) = (coeff n F).coeff m := by
  simp [slice]

private abbrev liftSeries := PowerSeries.map (Polynomial.C : ℤ →+* Polynomial ℤ)
private abbrev mark (a : ℤ) (j : ℕ) : PowerSeries (Polynomial ℤ) :=
  C (Polynomial.C a * Polynomial.X ^ j)

private theorem slice_mul_lift (m : ℕ) (F : PowerSeries (Polynomial ℤ)) (g : PowerSeries ℤ) :
    slice m (F * liftSeries g) = slice m F * g := by
  ext n
  simp only [coeff_slice, coeff_mul, coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C]

-- Multiplying by a y-monomial shifts the slice and scales it by its coefficient.
private theorem slice_mul_marked (m j : ℕ) (a : ℤ) (F : PowerSeries (Polynomial ℤ))
    (g : PowerSeries ℤ) :
    slice m (F * mark a j * liftSeries g) =
      if j ≤ m then slice (m - j) F * C a * g else 0 := by
  rw [slice_mul_lift]
  suffices shift : slice m (F * mark a j) = if j ≤ m then slice (m - j) F * C a else 0 by
    rw [shift, ite_mul, zero_mul]
  ext n
  by_cases h : j ≤ m <;>
    simp only [h, ↓reduceIte, coeff_slice, coeff_mul_C, mark, ← mul_assoc,
      Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, map_zero]

private theorem slice_one (m : ℕ) : slice m 1 = if m = 0 then 1 else 0 := by
  ext n
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;>
    simp [coeff_slice, coeff_one, hm, hn, Polynomial.coeff_one]

private abbrev weight (m : ℕ) : ℤ := 2 ^ (m / 2)

private theorem slice_count (m : ℕ) :
    slice m (bivariateCountGF antiPalindromicCompositionCount) =
      slice m (bivariateCountGF reducedAntiPalindromicCompositionCount) * C (weight m) := by
  ext n
  have coeff_count (f : ℕ → ℕ → ℕ) :
      (coeff n (bivariateCountGF f)).coeff m =
        if m ∈ Finset.range (n + 1) then (f n m : ℤ) else 0 := by
    simp only [coeff_bivariateCountGF, Polynomial.finsetSum_coeff, Polynomial.coeff_natCast_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  rw [coeff_mul_C, coeff_slice, coeff_slice, coeff_count, coeff_count]
  split_ifs
  · rw [count_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  · rw [zero_mul]

private abbrev denom : PowerSeries ℤ := 1 - X - X ^ 2 + X ^ 3
private abbrev linearTerm : PowerSeries ℤ := X - X ^ 3
private abbrev numerator : PowerSeries (Polynomial ℤ) :=
  liftSeries denom + mark 1 1 * liftSeries linearTerm

private theorem slice_numerator (m : ℕ) :
    slice m numerator = (if m = 0 then denom else 0) + (if m = 1 then linearTerm else 0) := by
  have hD : slice m (liftSeries denom) = if m = 0 then denom else 0 := by
    rw [← one_mul (liftSeries denom), slice_mul_lift, slice_one, ite_mul, one_mul, zero_mul]
  have hL : slice m (mark 1 1 * liftSeries linearTerm) = if m = 1 then linearTerm else 0 := by
    have h := slice_mul_marked m 1 1 1 linearTerm
    simp only [one_mul, map_one, mul_one, slice_one, ite_mul, zero_mul, Nat.sub_eq_zero_iff_le] at h
    rw [h]
    split_ifs <;> (first | rfl | omega)
  rw [map_add, hD, hL]

private theorem slice_numerator_weight (m : ℕ) :
    slice m numerator * C (weight m) = slice m numerator := by
  rw [slice_numerator]
  rcases m with _ | (_ | m)
  · simp
  · simp
  · simp

-- A shift by two parts adds one new mirror pair. The unshifted terms all have the same weight.
private theorem slice_transport (m : ℕ) :
    let A := bivariateCountGF antiPalindromicCompositionCount
    let R := bivariateCountGF reducedAntiPalindromicCompositionCount
    slice m (A * liftSeries denom - A * mark 2 2 * liftSeries (X ^ 3)) =
      slice m (R * liftSeries denom - R * mark 1 2 * liftSeries (X ^ 3)) * C (weight m) := by
  dsimp only
  rw [map_sub, map_sub, slice_mul_marked, slice_mul_marked,
    slice_mul_lift m _ denom, slice_mul_lift m _ denom, slice_count]
  by_cases hm : 2 ≤ m
  · have hd : m / 2 = (m - 2) / 2 + 1 := by omega
    have hw : weight m = weight (m - 2) * 2 := by
      change (2 : ℤ) ^ (m / 2) = 2 ^ ((m - 2) / 2) * 2
      rw [hd, pow_succ]
    simp only [hm, ↓reduceIte, map_one, mul_one, slice_count]
    rw [mul_assoc _ (C (weight (m - 2))) (C 2), ← map_mul, ← hw]
    ring
  · simp only [hm, ↓reduceIte, sub_zero]
    ring

private theorem identity :
    let A := bivariateCountGF antiPalindromicCompositionCount
    A * liftSeries denom - A * mark 2 2 * liftSeries (X ^ 3) = numerator := by
  have hr : bivariateCountGF reducedAntiPalindromicCompositionCount * liftSeries denom -
      bivariateCountGF reducedAntiPalindromicCompositionCount * mark 1 2 * liftSeries (X ^ 3) =
      numerator := by
    convert bivariateCountGF_reducedAntiPalindromic using 1 <;>
      simp only [liftSeries, denom, numerator, linearTerm, mark, map_sub, map_add, map_pow,
        map_one, PowerSeries.map_X, one_mul, pow_one] <;> ring
  dsimp only
  apply PowerSeries.ext
  intro n
  apply AddMonoidAlgebra.ext
  ext m
  rw [← coeff_slice, ← coeff_slice, slice_transport, hr, slice_numerator_weight]

end

end AntiPalindromicGeneratingFunction

/-- **Generating function of anti-palindromic compositions.** Let $ap(n, m)$ be the number of
anti-palindromic compositions of $n$ with $m$ parts, and let
$Ap(x, y) = \sum_{n \ge 0} \sum_{m=0}^{n} ap(n, m)\, x^n y^m \in \mathbb{Z}[y][[x]]$. Then
$Ap(x, y)\,(1 - x - x^2 + x^3 - 2x^3y^2) = 1 - x - x^2 + x^3 + xy - x^3y$, that is,
$Ap(x, y) = (1 - x - x^2 + x^3 + xy - x^3y)/(1 - x - x^2 + x^3 - 2x^3y^2)$.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 6 (`integers-2024-A35-thm-6`). -/
public theorem bivariateCountGF_antiPalindromic :
    bivariateCountGF antiPalindromicCompositionCount *
        (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 -
          PowerSeries.C (2 * Polynomial.X ^ 2) * PowerSeries.X ^ 3) =
      1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
        PowerSeries.C Polynomial.X * PowerSeries.X -
          PowerSeries.C Polynomial.X * PowerSeries.X ^ 3 := by
  convert AntiPalindromicGeneratingFunction.identity using 1 <;>
    simp only [AntiPalindromicGeneratingFunction.liftSeries,
      AntiPalindromicGeneratingFunction.denom,
      AntiPalindromicGeneratingFunction.numerator, AntiPalindromicGeneratingFunction.linearTerm,
      AntiPalindromicGeneratingFunction.mark, map_sub, map_add, map_pow, map_one, PowerSeries.map_X,
      Polynomial.C_ofNat, pow_one, one_mul] <;> ring

end MetaMathlibExt
