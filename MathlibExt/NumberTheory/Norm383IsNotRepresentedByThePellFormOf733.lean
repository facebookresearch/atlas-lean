/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.List.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # A reduced square sieve at radicand 733 -/

namespace MetaMathlibExt

private lemma minimal {D N : ℤ} (H : ∃ x y : ℤ, x ^ 2 - D * y ^ 2 = N) :
    ∃ X Y : ℤ, 0≤X ∧ 0≤Y ∧ X^2-D*Y^2=N ∧ ∀ x y : ℤ, x^2-D*y^2=N → Y≤|y| := by
  classical
  let P (n : ℕ) := ∃ x y : ℤ, x^2-D*y^2=N ∧ y.natAbs=n
  have h : ∃ n, P n := by obtain ⟨x,y,e⟩ := H; exact ⟨_,x,y,e,rfl⟩
  obtain ⟨x,y,e,hY⟩ := Nat.find_spec h
  refine ⟨|x|,|y|,abs_nonneg _,abs_nonneg _,by simpa only [sq_abs] using e,?_⟩
  intro a b eq; rw [← Int.natCast_natAbs,← Int.natCast_natAbs,hY]
  exact_mod_cast Nat.find_min' h (show P b.natAbs from ⟨a,b,eq,rfl⟩)

private def mods : List ℕ := [16,9,5,7,11,13,17,19,23,29,31]
private def hits (m r : ℕ) := (List.range m).any (fun a ↦ a^2%m=(733*r^2+383)%m)
private def pass (y : ℕ) := mods.all (fun m ↦ hits m (y%m))
private def allowed (m : ℕ) := (List.range m).filter (hits m)
private lemma ok {x y : ℕ} (E : x ^ 2 = 733 * y ^ 2 + 383) : pass y := by
  rw [pass,List.all_eq_true]; intro m hm; have pos : 0<m := by
    change m ∈ [16,9,5,7,11,13,17,19,23,29,31] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm; omega
  rw [hits,List.any_eq_true]; refine ⟨x%m,List.mem_range.mpr (Nat.mod_lt _ pos),?_⟩
  simp only [decide_eq_true_eq]; apply Nat.ModEq.trans ((Nat.mod_modEq _ _).pow 2)
  rw [E]; exact ((Nat.ModEq.refl 733).mul ((Nat.mod_modEq y m).symm.pow 2)).add_right 383
private def fast (y : ℕ) : Bool :=
  [3,5,11,13].contains (y%16) &&
  [1,8].contains (y%9) &&
  [1,2,3,4].contains (y%5) &&
  [2,3,4,5].contains (y%7) &&
  [0,1,2,4,7,9,10].contains (y%11) &&
  [2,3,5,6,7,8,10,11].contains (y%13) &&
  [0,2,5,6,8,9,11,12,15].contains (y%17) &&
  [2,3,6,8,9,10,11,13,16,17].contains (y%19) &&
  [1,2,4,5,7,9,14,16,18,19,21,22].contains (y%23) &&
  [0,2,3,6,8,9,10,13,16,19,20,21,23,26,27].contains (y%29) &&
  [1,3,6,8,9,12,14,15,16,17,19,22,23,25,28,30].contains (y%31)
private lemma fastEq (y : ℕ) : pass y=fast y := by
  have h (m : ℕ) (p : 0<m) : hits m (y%m)=(allowed m).contains (y%m) := by
    simp [allowed,List.mem_range,Nat.mod_lt _ p]
  simp only [pass,mods,List.all_cons,List.all_nil,Bool.and_true,fast]
  have H16 := h 16 (by decide)
  rw [show allowed 16=[3,5,11,13] by decide +kernel] at H16
  have H9 := h 9 (by decide)
  rw [show allowed 9=[1,8] by decide +kernel] at H9
  have H5 := h 5 (by decide)
  rw [show allowed 5=[1,2,3,4] by decide +kernel] at H5
  have H7 := h 7 (by decide)
  rw [show allowed 7=[2,3,4,5] by decide +kernel] at H7
  have H11 := h 11 (by decide)
  rw [show allowed 11=[0,1,2,4,7,9,10] by decide +kernel] at H11
  have H13 := h 13 (by decide)
  rw [show allowed 13=[2,3,5,6,7,8,10,11] by decide +kernel] at H13
  have H17 := h 17 (by decide)
  rw [show allowed 17=[0,2,5,6,8,9,11,12,15] by decide +kernel] at H17
  have H19 := h 19 (by decide)
  rw [show allowed 19=[2,3,6,8,9,10,11,13,16,17] by decide +kernel] at H19
  have H23 := h 23 (by decide)
  rw [show allowed 23=[1,2,4,5,7,9,14,16,18,19,21,22] by decide +kernel] at H23
  have H29 := h 29 (by decide)
  rw [show allowed 29=[0,2,3,6,8,9,10,13,16,19,20,21,23,26,27] by decide +kernel] at H29
  have H31 := h 31 (by decide)
  rw [show allowed 31=[1,3,6,8,9,12,14,15,16,17,19,22,23,25,28,30] by decide +kernel] at H31
  rw [H16,H9,H5,H7,H11,H13,H17,H19,H23,H29,H31]; simp only [Bool.and_assoc]
set_option maxRecDepth 32768 in
private lemma checked : ∀ y : Fin 7144, fast y = true ↔ y.val=2069 ∨ y.val=5309 ∨ y.val=6533 := by
  intro y; let i : Fin 112 := ⟨y.val/64,by omega⟩; let j : Fin 64 := ⟨y.val%64,by omega⟩
  have E : 64*i.val+j.val=y.val := Nat.div_add_mod ..
  rw [← E]; exact (show ∀ i : Fin 112, ∀ j : Fin 64, let k := 64*i.val+j.val
    fast k=true ↔ k=2069 ∨ k=5309 ∨ k=6533 by decide +kernel) i j

set_option maxRecDepth 32768 in
private lemma no733 : ¬∃ x y : ℤ, x^2-733*y^2=383 := by
  intro H; obtain ⟨x,y,X,Y,E,M⟩ := minimal H
  have bound : y≤7143 := by
    by_contra! L; have Y1 : 7144≤y := by omega
    have Y2 : (7144:ℤ)^2≤y^2 := (sq_le_sq₀ (by decide) Y).mpr Y1
    have lo : 195307848*y<7213860*x := (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
      nlinarith only [E,Y2])
    have hi : 7213860*x<195307850*y := (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
      nlinarith only [E,Y2])
    have e : (195307849*x-5287759380*y)^2-733*(195307849*y-7213860*x)^2=383 := by
      linear_combination E
    have m := M _ _ e; have lt : |195307849*y-7213860*x|<y := abs_lt.mpr ⟨by omega,by omega⟩
    omega
  let j : Fin 7144 := ⟨y.toNat,by omega⟩
  have eq : 733*j.val^2+383=x.toNat^2 := by
    change 733*y.toNat^2+383=x.toNat^2; zify; rw [Int.toNat_of_nonneg X,Int.toNat_of_nonneg Y]
    linarith
  have h := ok eq.symm; rw [fastEq] at h; have C := (checked j).mp h
  have T : (733*j.val^2+383).sqrt^2=733*j.val^2+383 := by rw [eq,Nat.sqrt_eq']
  rcases C with H|H|H <;> rw [H] at T
  · exact (by decide +kernel : ¬(733*2069^2+383).sqrt^2=733*2069^2+383) T
  · exact (by decide +kernel : ¬(733*5309^2+383).sqrt^2=733*5309^2+383) T
  · exact (by decide +kernel : ¬(733*6533^2+383).sqrt^2=733*6533^2+383) T

/-- **The Pell form of radicand 733 never represents 383 over the integers.**
No integers $x,y$ satisfy $x^2-733y^2=383$. Moreover $195307849^2-733\cdot 7213860^2=1$, and
for every integer $0\le y\le 7143$, the number $733y^2+383$ is a square modulo each of
$16,9,5,7,11,13,17,19,23,29,31$ if and only if $y\in\{2069,5309,6533\}$.

Source: K. Conrad, [*Pell’s equation, II*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn2.pdf),
Example 4.7, p. 9. The modular sieve and its three survivors are derived here. -/
public theorem norm_383_is_not_represented_by_the_pell_form_of_733 :
    (¬∃ x y : ℤ, x^2-733*y^2=383) ∧ (195307849:ℤ)^2-733*7213860^2=1 ∧
    ∀ y : ℕ, y≤7143 →
      (([16,9,5,7,11,13,17,19,23,29,31] : List ℕ).all (fun m ↦
        (List.range m).any (fun a ↦ a^2%m=(733*(y%m)^2+383)%m)) = true ↔
        y=2069 ∨ y=5309 ∨ y=6533) := by
  refine ⟨no733,by decide,?_⟩; intro y hy; change pass y = true ↔ _
  rw [fastEq]; exact checked ⟨y,by omega⟩

end MetaMathlibExt
