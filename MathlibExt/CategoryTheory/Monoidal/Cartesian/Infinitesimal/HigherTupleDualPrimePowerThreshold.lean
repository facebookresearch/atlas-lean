/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualWordMultiplicity
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The intermediate dual augmentation over prime-power residue rings

Scalar coordinates must contain the prime to the power given by the ceiling of
`e / (k+1)`. In a word with one occurrence of a second label, the coefficient
at that label has no multiplicity factor to cancel a product of `k` coordinates.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

local notation "occ[" w "," i "]" => Finset.card (Finset.filter (fun j ↦ w j = i) Finset.univ)
local notation "A[" p "," e "]" => ZMod (p ^ e)

private theorem primePowerZero {p e : ℕ} (hp : p.Prime) (s : ℕ) :
    (p : A[p,e]) ^ s = 0 ↔ e ≤ s := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hp.one_lt]

private theorem thresholdDvd {p e k : ℕ} (hp : p.Prime) (x : A[p,e])
    (hx : x ^ (k + 1) = 0) : (p : A[p,e]) ^ (e ⌈/⌉ (k + 1)) ∣ x := by
  let _ : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hz : x.val = 0
  · rw [← ZMod.natCast_zmod_val x, hz, Nat.cast_zero]
    exact dvd_zero _
  have hpow : p ^ e ∣ x.val ^ (k + 1) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_pow, ZMod.natCast_zmod_val]
    exact hx
  have hfactor := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hz)).1 hpow
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfactor
  obtain ⟨q, hq⟩ := (hp.pow_dvd_iff_le_factorization hz).2
    ((ceilDiv_le_iff_le_mul (Nat.succ_pos k)).2 hfactor)
  refine ⟨(q : A[p,e]), ?_⟩
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]

private theorem count_sum {k n : ℕ} (w : Fin (k + 1) → Fin n) :
    (∑ i, occ[w,i]) = k + 1 := by
  simpa using (Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ w)

private theorem erase_count_sum {k n : ℕ} (w : Fin (k + 1) → Fin n) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, occ[w,j]) + occ[w,i] = k + 1 := by
  exact (Finset.sum_erase_add (s := Finset.univ) (fun j : Fin n ↦ occ[w,j])
    (Finset.mem_univ i)).trans (count_sum w)

private theorem scalarMultiplicities {p e k n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    (∀ a : Fin n → A[p,e], (∀ w : Fin (k + 1) → Fin n, (∏ j, a (w j)) = 0) →
      ∀ (w : Fin (k + 1) → Fin n) (i : Fin n),
        (occ[w,i] : A[p,e]) * a i ^ (occ[w,i] - 1) *
          (∏ l ∈ Finset.univ.erase i, a l ^ occ[w,l]) = 0) ↔ e ≤ k * (e ⌈/⌉ (k + 1)) := by
  let d := e ⌈/⌉ (k + 1)
  let g : A[p,e] := (p : A[p,e]) ^ d
  have powg (s : ℕ) : g ^ s = 0 ↔ e ≤ s * d := by
    change ((p : A[p,e]) ^ d) ^ s = 0 ↔ e ≤ s * d
    rw [← pow_mul, primePowerZero hp, Nat.mul_comm d s]
  constructor
  · intro h
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have unequal : i₀ ≠ i₁ := by
      intro eq
      have he := congrArg Fin.val eq
      change 0 = 1 at he
      omega
    let w : Fin (k + 1) → Fin n := Fin.cons i₁ (fun _ ↦ i₀)
    have singleton : Finset.filter (fun j ↦ w j = i₁) Finset.univ = {0} := by
      ext j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · simp [w]
      · simp [w, unequal]
    have one : occ[w,i₁] = 1 := by rw [singleton]; simp
    have rest : (∑ j ∈ Finset.univ.erase i₁, occ[w,j]) = k := by
      have hh := erase_count_sum w i₁
      rw [one] at hh
      omega
    have words (_v : Fin (k + 1) → Fin n) : (∏ _j : Fin (k + 1), g) = 0 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, powg]
      exact (ceilDiv_le_iff_le_mul (Nat.succ_pos k)).1 (le_refl d)
    have coeff := h (fun _ ↦ g) words w i₁
    simp only [one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul,
      Finset.prod_pow_eq_pow_sum, rest] at coeff
    exact (powg k).1 coeff
  · intro he a words w i
    by_cases hocc : occ[w,i] = 0
    · simp [hocc]
    have divides (j : Fin n) : g ∣ a j := by
      apply thresholdDvd hp
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using words (fun _ ↦ j)
    have count : occ[w,i] - 1 + ∑ l ∈ Finset.univ.erase i, occ[w,l] = k := by
      have sum := erase_count_sum w i
      omega
    have hd := mul_dvd_mul (pow_dvd_pow_of_dvd (divides i) (occ[w,i] - 1))
      (Finset.prod_dvd_prod_of_dvd (s := Finset.univ.erase i)
        (fun l ↦ g ^ occ[w,l]) (fun l ↦ a l ^ occ[w,l])
        (fun l _ ↦ pow_dvd_pow_of_dvd (divides l) (occ[w,l])))
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, count, (powg k).2 he] at hd
    rw [mul_assoc, zero_dvd_iff.mp hd, mul_zero]

variable {p e : ℕ} [CommRingObj (C := Type) A[p,e]]

local notation "D" => dualNumberObj A[p,e]
local notation "aug" =>
  (CommRingObjCat.Hom.mk (dualNumberObj.fstHom A[p,e]) :
    CommRingObjCat.mk D ⟶ CommRingObjCat.mk A[p,e])
local notation "inc[" X "," k "," n "]" =>
  (polynomialLocus.ι X (Int.castRingHom (𝟙_ _ ⟶ X)) (higherInfinitesimalEquations k n) :
    higherInfinitesimalsTuple X k n ⟶ ∏ᶜ fun _ : Fin n ↦ X)

/-- Over `ZMod (p^e)` with its ordinary ring structure on global elements, the original
intermediate-arity dual augmentation square is a pullback exactly when `k` coordinates
at the scalar threshold already multiply to zero. The ring equivalence identifies the
ring object's global-element operations with those of the residue ring. -/
theorem isPullback_dualAugmentation_primePower_iff
    (hp : p.Prime) (_he : 0 < e) (k n : ℕ) (hn : 2 ≤ n) (hk : n ≤ k)
    (eval : (𝟙_ Type ⟶ A[p,e]) ≃+* A[p,e]) :
    IsPullback (map k n aug) (inc[D,k,n]) (inc[A[p,e],k,n])
      (Limits.Pi.map (f := fun _ : Fin n ↦ D) (g := fun _ : Fin n ↦ A[p,e])
        (fun _ ↦ dualNumberObj.fstHom A[p,e])) ↔ e ≤ k * (e ⌈/⌉ (k + 1)) := by
  rw [isPullback_dualAugmentation_iff_word_multiplicities _ k n hn hk,
    ← scalarMultiplicities (e := e) hp hn]
  constructor
  · intro h a words w i
    have pre (v : Fin (k + 1) → Fin n) : (∏ j, eval.symm (a (v j))) = 0 := by
      rw [← map_prod, words, map_zero]
    simpa only [map_mul, map_prod, map_pow, map_natCast, map_zero, RingEquiv.apply_symm_apply]
      using congrArg eval (h (fun i ↦ eval.symm (a i)) pre w i)
  · intro h a words w i
    have after (v : Fin (k + 1) → Fin n) : (∏ j, eval (a (v j))) = 0 := by
      rw [← map_prod, words, map_zero]
    apply eval.injective
    simpa only [map_mul, map_prod, map_pow, map_natCast, map_zero]
      using h (fun i ↦ eval (a i)) after w i

end CategoryTheory.higherInfinitesimalsTuple
