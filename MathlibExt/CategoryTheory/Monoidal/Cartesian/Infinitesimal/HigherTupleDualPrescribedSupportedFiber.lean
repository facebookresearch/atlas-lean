/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber

/-!
# The dual augmentation fiber at a scalar tuple supported at one label

Only a pure word or a word with one occurrence away from the distinguished label
can give a nonzero equation on the epsilon coefficients.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u

private theorem supportedWordEquations {A : Type u} [CommRing A] (k n : ℕ)
    (i₀ : Fin (n + 2)) (a b : Fin (n + 2) → A) (ha : ∀ i ≠ i₀, a i = 0) :
    (∀ w : Fin (k + 1) → Fin (n + 2),
      (∑ j, b (w j) * ∏ l ∈ Finset.univ.erase j, a (w l)) = 0) ↔
    ((k + 1 : ℕ) : A) * a i₀ ^ k * b i₀ = 0 ∧ ∀ i ≠ i₀, a i₀ ^ k * b i = 0 := by
  let D := Fin (k + 1)
  let word (w : D → Fin (n + 2)) := ∑ j, b (w j) * ∏ l ∈ Finset.univ.erase j, a (w l)
  change (∀ w, word w = 0) ↔ _
  have prod_active (w : D → Fin (n + 2)) (j : D) (h : ∀ l ≠ j, w l = i₀) :
      (∏ l ∈ Finset.univ.erase j, a (w l)) = a i₀ ^ k := by
    calc
      _ = ∏ _l ∈ Finset.univ.erase j, a i₀ :=
        Finset.prod_congr rfl fun l hl ↦ congrArg a (h l (Finset.mem_erase.mp hl).1)
      _ = a i₀ ^ k := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ j), D]
  have pure : word (fun _ ↦ i₀) = ((k + 1 : ℕ) : A) * a i₀ ^ k * b i₀ := by
    change (∑ j : D, b i₀ * ∏ _l ∈ Finset.univ.erase j, a i₀) = _
    simp only [prod_active (fun _ ↦ i₀) _ (by intros; rfl), Finset.sum_const,
      Finset.card_univ, D, Fintype.card_fin, nsmul_eq_mul]
    ac_rfl
  have single (w : D → Fin (n + 2)) (j : D) (hj : w j ≠ i₀) :
      word w = b (w j) * ∏ l ∈ Finset.univ.erase j, a (w l) := by
    unfold word
    apply Finset.sum_eq_single j
    · intro l _ hlj
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hlj, Finset.mem_univ j⟩)
        (ha (w j) hj), mul_zero]
    · simp
  constructor
  · intro h
    refine ⟨pure.symm.trans (h _), ?_⟩
    intro i hi
    let j : D := 0
    let w : D → Fin (n + 2) := Function.update (fun _ ↦ i₀) j i
    have hwj : w j = i := Function.update_self _ _ _
    have hw (l : D) (hl : l ≠ j) : w l = i₀ := Function.update_of_ne hl _ _
    have hw₀ := h w
    rw [single w j (hwj ▸ hi), prod_active w j hw, hwj, mul_comm] at hw₀
    exact hw₀
  · rintro ⟨h₀, h⟩ w
    by_cases all : ∀ l, w l = i₀
    · rw [show w = (fun _ ↦ i₀) from funext all, pure, h₀]
    · obtain ⟨j, hj⟩ := not_forall.mp all
      rw [single w j hj]
      by_cases one : ∀ l ≠ j, w l = i₀
      · rw [prod_active w j one, mul_comm]
        exact h (w j) hj
      · push Not at one
        obtain ⟨l, hlj, hl⟩ := one
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩)
          (ha (w l) hl), mul_zero]

variable {R : CommRingObjCat (Type u)} {T : Type u} (k n : ℕ)

local notation "S" => (T ⟶ R.X)
local notation "L" => higherInfinitesimalsTuple R.X (k + 1) (n + 2)
local notation "Lε" => higherInfinitesimalsTuple (dualNumberObj R.X) (k + 1) (n + 2)
local notation "aug" =>
  (CommRingObjCat.Hom.mk (dualNumberObj.fstHom R.X) :
    CommRingObjCat.mk (dualNumberObj R.X) ⟶ R)
local notation "scalar[" y "," i "]" => y ≫ coord R.X (k + 1) (n + 2) i

/-- At order `k + 1` and arity `n + 2`, suppose the scalar tuple `y` is zero off `i₀`.
Write `a` for its `i₀`-coordinate in the ring of scalar points `T ⟶ R.X`. Then the
original epsilon read identifies the augmentation fiber with coefficient tuples `b`
for which `(k + 2) * a^(k + 1) * b i₀ = 0` and `a^(k + 1) * b i = 0` for `i ≠ i₀`.
The inverse uses the original prescribed-scalar lift. -/
def dualPrescribedFiberEquiv_of_supported (y : T ⟶ L) (i₀ : Fin (n + 2))
    (hy : ∀ i ≠ i₀, scalar[y,i] = 0) :
    {x : T ⟶ Lε // x ≫ map (k + 1) (n + 2) aug = y} ≃
      {b : Fin (n + 2) → S //
        ((k + 2 : ℕ) : S) * scalar[y,i₀] ^ (k + 1) * b i₀ = 0 ∧
          ∀ i ≠ i₀, scalar[y,i₀] ^ (k + 1) * b i = 0} :=
  (dualPrescribedFiberEquiv (k + 1) (n + 2) y).trans
    (Equiv.subtypeEquivRight fun b ↦
      supportedWordEquations (k + 1) n i₀ (fun i ↦ scalar[y,i]) b hy)

end CategoryTheory.higherInfinitesimalsTuple
