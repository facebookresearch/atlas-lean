/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.CategoryTheory.Monad.Bar
public import MathlibExt.AlgebraicTopology.SimplicialObject.ToSimplicial

/-!
# Two-sided bar: simplicial assembly

Mathematical source: J. P. May, *The Geometry of Iterated Loop Spaces*,
Lecture Notes in Mathematics 271, Springer, 1972, Chapter 9,
Construction 9.6 and Remark 9.12, <https://doi.org/10.1007/BFb0067491>.

May's functor-valued two-sided bar has degree `n` of the form `Y C^n X`;
here `B(R,T,L)_n = R(T^n(L(-)))`, written in Lean's diagrammatic functor
order as `L.functor ⋙ monadPow T n ⋙ R.functor`. This API publicly counts
faces from the right-module end (`d₀` is the right action and `d_{n+1}`
the left action), while the internal `muAtPos`/`etaAtPos` count from the
left-module end and `barMuAtPos`/`barEtaAtPos` apply `Fin.rev`.

This module assembles the already-proved bar operators into
`SimplicialObject.Data` (`barData`) and the genuine two-sided bar (`twoSidedBar`).

This module does not reprove monad/module calculus and adds no
augmentations or contractions.
-/

@[expose] public section

namespace CategoryTheory
namespace Monad

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {A : Type u₃} [Category.{v₃} A]

section FinRevLemmas

/--
Index conversion: `Fin.castSucc` commutes with `Fin.rev` up to `Fin.succ`,
transporting public right-counted bar indices to raw left-counted positions.
-/
theorem fin_rev_castSucc {n : ℕ} (i : Fin n) :
    (Fin.castSucc i : Fin (n + 1)).rev = (i.rev).succ :=
  Fin.rev_castSucc i

theorem fin_rev_succ {n : ℕ} (i : Fin n) :
    (Fin.succ i : Fin (n + 1)).rev = (i.rev).castSucc :=
  Fin.rev_succ i

theorem fin_rev_le_iff {n : ℕ} {i j : Fin n} : j.rev ≤ i.rev ↔ i ≤ j := by
  rw [Fin.rev_le_rev]

end FinRevLemmas

section BarFaceHelpers

variable {T : Monad C} {R : RightModule T D} {L : LeftModule A T}

/--
Right endpoint: face index `0` (`d₀`) is the iterated right action
`rightActionPow`.
-/
lemma barFaceApp_of_val_zero {n : ℕ} {a : A} {i : Fin (n + 2)} (hi : i.val = 0) :
    barFaceApp (T := T) (R := R) (L := L) n i a = rightActionPow T R n (L.functor.obj a) := by
  unfold barFaceApp
  rw [dite_eq_left hi]

/-- Left endpoint: face index `n + 1` (`d_{n+1}`) is the mapped left action. -/
lemma barFaceApp_of_val_last {n : ℕ} {a : A} {i : Fin (n + 2)} (hi : i.val = n + 1) :
    barFaceApp (T := T) (R := R) (L := L) n i a =
      R.functor.map ((monadPow T n).map (L.action.app a)) := by
  have h0 : ¬ (i.val = 0) := by omega
  unfold barFaceApp
  rw [dite_eq_right h0, dite_eq_left hi]

/--
Interior faces: index `i.val = k.val + 1` acts by mapped `barMuAtPos`
(that is, `muAtPos` at the reversed index `k.rev`).
-/
lemma barFaceApp_of_middle {n : ℕ} {a : A} {i : Fin (n + 2)} {k : Fin n}
    (hk : i.val = k.val + 1) :
    barFaceApp (T := T) (R := R) (L := L) n i a =
      R.functor.map (barMuAtPos T n k (L.functor.obj a)) := by
  have h_eq : i = ⟨k.val + 1, by omega⟩ := by
    apply Fin.ext
    simp [hk]
  rw [h_eq]
  exact barFaceApp_middle (T := T) (R := R) (L := L) n k a

end BarFaceHelpers

section FaceFace

variable {T : Monad C} {R : RightModule T D} {L : LeftModule A T}

/--
A natural number `v` with `0 < v ≤ n` is `k.val + 1` for some `k : Fin n`. Used to write
an interior face index (value `v`) in the form expected by `barFaceApp_of_middle`.
-/
private lemma exists_fin_eq_val_add_one {n v : ℕ} (h0 : 0 < v) (hle : v ≤ n) :
    ∃ k : Fin n, v = k.val + 1 := by
  let x : Fin (n + 1) := ⟨v, Nat.lt_succ_of_le hle⟩
  have hx : x ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp [x] at this
    omega
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hx
  exact ⟨k, congrArg Fin.val hk.symm⟩

theorem barFaceApp_face_face (n : ℕ) (i j : Fin (n + 2)) (hij : i ≤ j) (a : A) :
    barFaceApp (T := T) (R := R) (L := L) (n + 1) j.succ a ≫
      barFaceApp (T := T) (R := R) (L := L) n i a =
    barFaceApp (T := T) (R := R) (L := L) (n + 1) i.castSucc a ≫
      barFaceApp (T := T) (R := R) (L := L) n j a := by
  have hij_val : i.val ≤ j.val := (Fin.le_def.mp hij)
  by_cases hi0 : i.val = 0
  · rw [barFaceApp_of_val_zero (T := T) (R := R) (L := L) hi0,
      barFaceApp_of_val_zero (T := T) (R := R) (L := L) (i := i.castSucc) (by simp [hi0])]
    by_cases hj0 : j.val = 0
    · have h_rev : (⟨0, by omega⟩ : Fin (n + 1)).rev = ⟨n, by omega⟩ := by
        apply Fin.ext
        simp [Fin.rev]
      rw [barFaceApp_of_middle (T := T) (R := R) (L := L) (i := j.succ) (k := ⟨0, by omega⟩)
          (by simp [hj0]),
        barFaceApp_of_val_zero (T := T) (R := R) (L := L) hj0]
      simp only [barMuAtPos, h_rev]
      exact (rightActionPow_assoc_last (T := T) (R := R) (n := n) (X := L.functor.obj a)).symm
    · by_cases hjLast : j.val = n + 1
      · rw [barFaceApp_of_val_last (T := T) (R := R) (L := L) (i := j.succ) (by simp [hjLast]),
          barFaceApp_of_val_last (T := T) (R := R) (L := L) hjLast]
        exact rightActionPow_leftAction T R L n a
      · obtain ⟨j0, hj⟩ := exists_fin_eq_val_add_one (n := n) (v := j.val) (by omega) (by omega)
        rw [barFaceApp_of_middle (T := T) (R := R) (L := L) (i := j.succ) (k := j0.succ)
            (by simp [hj]),
          barFaceApp_of_middle (T := T) (R := R) (L := L) hj]
        simp only [barMuAtPos, fin_rev_succ]
        exact rightActionPow_mu_castSucc T R n j0.rev (L.functor.obj a)
  · by_cases hiLast : i.val = n + 1
    · have hjLast : j.val = n + 1 := by omega
      have h_rev : (⟨n, by omega⟩ : Fin (n + 1)).rev = ⟨0, by omega⟩ := by
        apply Fin.ext
        simp [Fin.rev]
      rw [barFaceApp_of_val_last (T := T) (R := R) (L := L) (i := j.succ) (by simp [hjLast]),
        barFaceApp_of_val_last (T := T) (R := R) (L := L) hiLast,
        barFaceApp_of_middle (T := T) (R := R) (L := L) (i := i.castSucc) (k := ⟨n, by omega⟩)
          (by simp [hiLast]),
        barFaceApp_of_val_last (T := T) (R := R) (L := L) hjLast, leftAction_assoc_zero]
      simp only [barMuAtPos, h_rev]
    · obtain ⟨i0, hi⟩ := exists_fin_eq_val_add_one (n := n) (v := i.val) (by omega) (by omega)
      rw [barFaceApp_of_middle (T := T) (R := R) (L := L) hi,
        barFaceApp_of_middle (T := T) (R := R) (L := L) (i := i.castSucc) (k := i0.castSucc)
          (by simp [hi])]
      by_cases hjLast : j.val = n + 1
      · rw [barFaceApp_of_val_last (T := T) (R := R) (L := L) (i := j.succ) (by simp [hjLast]),
          barFaceApp_of_val_last (T := T) (R := R) (L := L) hjLast]
        simp only [barMuAtPos, fin_rev_castSucc]
        exact (leftAction_mu_succ (T := T) (R := R) (L := L) n i0.rev a).symm
      · obtain ⟨j0, hj⟩ := exists_fin_eq_val_add_one (n := n) (v := j.val) (by omega) (by omega)
        have h_le_rev : j0.rev ≤ i0.rev := by
          rw [fin_rev_le_iff, Fin.le_def]
          omega
        rw [barFaceApp_of_middle (T := T) (R := R) (L := L) (i := j.succ) (k := j0.succ)
            (by simp [hj]),
          barFaceApp_of_middle (T := T) (R := R) (L := L) hj]
        simp only [barMuAtPos, fin_rev_castSucc, fin_rev_succ]
        rw [← R.functor.map_comp, ← R.functor.map_comp,
          muAtPos_face_face (T := T) n j0.rev i0.rev h_le_rev (L.functor.obj a)]

theorem barFace_face (n : ℕ) (i j : Fin (n + 2)) (hij : i ≤ j) :
    barFace (T := T) (R := R) (L := L) (n + 1) j.succ ≫ barFace n i =
    barFace (T := T) (R := R) (L := L) (n + 1) i.castSucc ≫ barFace n j := by
  ext a : 2
  exact barFaceApp_face_face (T := T) (R := R) (L := L) n i j hij a

end FaceFace

section DegDeg

variable {T : Monad C} {R : RightModule T D} {L : LeftModule A T}

theorem barDegeneracyApp_sigma_sigma (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) (a : A) :
    (barDegeneracy (T := T) (R := R) (L := L) n j).app a ≫
      (barDegeneracy (T := T) (R := R) (L := L) (n + 1) i.castSucc).app a =
    (barDegeneracy (T := T) (R := R) (L := L) n i).app a ≫
      (barDegeneracy (T := T) (R := R) (L := L) (n + 1) j.succ).app a := by
  let X := L.functor.obj a
  have h_left_map :
      (barDegeneracy (T := T) (R := R) (L := L) n j).app a ≫
        (barDegeneracy (T := T) (R := R) (L := L) (n + 1) i.castSucc).app a =
      R.functor.map (barEtaAtPos T n j X ≫ barEtaAtPos T (n + 1) i.castSucc X) := by
    simp only [barDegeneracy]
    rw [← R.functor.map_comp]
  have h_right_map :
      (barDegeneracy (T := T) (R := R) (L := L) n i).app a ≫
        (barDegeneracy (T := T) (R := R) (L := L) (n + 1) j.succ).app a =
      R.functor.map (barEtaAtPos T n i X ≫ barEtaAtPos T (n + 1) j.succ X) := by
    simp only [barDegeneracy]
    rw [← R.functor.map_comp]
  rw [h_left_map, h_right_map]
  have hr1 : (Fin.castSucc i : Fin (n + 2)).rev = i.rev.succ := fin_rev_castSucc i
  have hr2 : (Fin.succ j : Fin (n + 2)).rev = j.rev.castSucc := fin_rev_succ j
  have h_inner :
      barEtaAtPos T n j X ≫ barEtaAtPos T (n + 1) i.castSucc X =
      barEtaAtPos T n i X ≫ barEtaAtPos T (n + 1) j.succ X := by
    calc
      barEtaAtPos T n j X ≫ barEtaAtPos T (n + 1) i.castSucc X
          = etaAtPos T n j.rev X ≫ etaAtPos T (n + 1) (i.castSucc).rev X := rfl
      _ = etaAtPos T n j.rev X ≫ etaAtPos T (n + 1) (i.rev.succ) X := by rw [hr1]
      _ = etaAtPos T n i.rev X ≫ etaAtPos T (n + 1) (j.rev.castSucc) X := by
            have hle : j.rev ≤ i.rev := by
              rwa [fin_rev_le_iff]
            have heq := etaAtPos_deg_deg (T := T) n j.rev i.rev hle X
            exact heq.symm
      _ = etaAtPos T n i.rev X ≫ etaAtPos T (n + 1) (j.succ).rev X := by rw [← hr2]
      _ = barEtaAtPos T n i X ≫ barEtaAtPos T (n + 1) j.succ X := rfl
  rw [h_inner]

theorem barDegeneracy_sigma_sigma (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) :
    barDegeneracy (T := T) (R := R) (L := L) n j ≫
      barDegeneracy (T := T) (R := R) (L := L) (n + 1) i.castSucc =
    barDegeneracy (T := T) (R := R) (L := L) n i ≫
      barDegeneracy (T := T) (R := R) (L := L) (n + 1) j.succ := by
  ext a : 2
  exact barDegeneracyApp_sigma_sigma n i j hij a

end DegDeg

section DegFaceSelf

variable {T : Monad C} {R : RightModule T D} {L : LeftModule A T}

theorem barDegeneracyApp_self (n : ℕ) (i : Fin (n + 1)) (a : A) :
    (barDegeneracy (T := T) (R := R) (L := L) n i).app a ≫
      barFaceApp (T := T) (R := R) (L := L) n i.castSucc a =
    𝟙 _ := by
  let X := L.functor.obj a
  by_cases h0 : i.val = 0
  · have hi_cast_val : (Fin.castSucc i : Fin (n + 2)).val = 0 := by
      simp [Fin.castSucc, h0]
    have h_face : barFaceApp (T := T) (R := R) (L := L) n (Fin.castSucc i) a =
        rightActionPow T R n X :=
      barFaceApp_of_val_zero (T := T) (R := R) (L := L) hi_cast_val
    have h_rev : i.rev = ⟨n, by omega⟩ := by
      apply Fin.ext
      simp [Fin.rev, h0]
    have h_deg : (barDegeneracy (T := T) (R := R) (L := L) n i).app a =
        R.functor.map (etaAtPos T n ⟨n, by omega⟩ (L.functor.obj a)) := by
      simp only [barDegeneracy, barEtaAtPos, h_rev]
    rw [h_face, h_deg]
    have hX : (L.functor.obj a) = X := rfl
    rw [hX] at *
    exact rightActionPow_unit_last T R n X
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x := i) fun h => h0 (congrArg Fin.val h)
    rw [barFaceApp_of_middle (T := T) (R := R) (L := L) (i := k.succ.castSucc) (k := k) rfl]
    simp only [barDegeneracy, barEtaAtPos, barMuAtPos, fin_rev_succ]
    rw [← R.functor.map_comp, etaAtPos_castSucc_muAtPos]
    exact R.functor.map_id _

theorem barDegeneracy_self (n : ℕ) (i : Fin (n + 1)) :
    barDegeneracy (T := T) (R := R) (L := L) n i ≫
      barFace (T := T) (R := R) (L := L) n i.castSucc =
    𝟙 (barObj T R L n) := by
  ext a : 2
  exact barDegeneracyApp_self n i a

end DegFaceSelf

section DegFaceSucc

variable {T : Monad C} {R : RightModule T D} {L : LeftModule A T}

theorem barDegeneracyApp_succ (n : ℕ) (i : Fin (n + 1)) (a : A) :
    (barDegeneracy (T := T) (R := R) (L := L) n i).app a ≫
      barFaceApp (T := T) (R := R) (L := L) n i.succ a =
    𝟙 _ := by
  by_cases h_last : i.val = n
  · have hi_succ_val : (Fin.succ i : Fin (n + 2)).val = n + 1 := by
      simp [Fin.succ, h_last]
    have h_face : barFaceApp (T := T) (R := R) (L := L) n (Fin.succ i) a =
        R.functor.map ((monadPow T n).map (L.action.app a)) :=
      barFaceApp_of_val_last (T := T) (R := R) (L := L) hi_succ_val
    have h_rev : i.rev = ⟨0, by omega⟩ := by
      apply Fin.ext
      simp [Fin.rev, h_last]
    have h_deg : (barDegeneracy (T := T) (R := R) (L := L) n i).app a =
        R.functor.map (etaAtPos T n ⟨0, by omega⟩ (L.functor.obj a)) := by
      simp only [barDegeneracy, barEtaAtPos, h_rev]
    rw [h_face, h_deg]
    exact leftAction_unit_zero T R L n a
  · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (x := i) fun h => h_last (congrArg Fin.val h)
    rw [barFaceApp_of_middle (T := T) (R := R) (L := L) (i := k.castSucc.succ) (k := k) rfl]
    simp only [barDegeneracy, barEtaAtPos, barMuAtPos, fin_rev_castSucc]
    rw [← R.functor.map_comp, etaAtPos_succ_muAtPos]
    exact R.functor.map_id _

theorem barDegeneracy_succ (n : ℕ) (i : Fin (n + 1)) :
    barDegeneracy (T := T) (R := R) (L := L) n i ≫
      barFace (T := T) (R := R) (L := L) n i.succ =
    𝟙 (barObj T R L n) := by
  ext a : 2
  exact barDegeneracyApp_succ n i a

end DegFaceSucc

section DegFaceOfLe

variable {T : Monad C} {R : RightModule T D} {L : LeftModule A T}

theorem barDegeneracyApp_of_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (h : i ≤ j.castSucc) (a : A) :
    (barDegeneracy (T := T) (R := R) (L := L) (n + 1) j.succ).app a ≫
      barFaceApp (T := T) (R := R) (L := L) (n + 1) i.castSucc a =
    barFaceApp (T := T) (R := R) (L := L) n i a ≫
      (barDegeneracy (T := T) (R := R) (L := L) n j).app a := by
  let X := L.functor.obj a
  have h_val : i.val ≤ j.val := by
    have := Fin.le_def.mp h
    simpa using this
  simp only [barDegeneracy, barEtaAtPos, fin_rev_succ]
  by_cases hi0 : i.val = 0
  · rw [barFaceApp_of_val_zero (T := T) (R := R) (L := L) (i := i.castSucc) (by simp [hi0]),
      barFaceApp_of_val_zero (T := T) (R := R) (L := L) hi0]
    exact rightActionPow_eta_castSucc T R n j.rev X
  · obtain ⟨i0, hi⟩ := exists_fin_eq_val_add_one (n := n) (v := i.val) (by omega) (by omega)
    have h_le_rev : j.rev.val ≤ i0.rev.val := by
      simp only [Fin.val_rev]
      omega
    rw [barFaceApp_of_middle (T := T) (R := R) (L := L) (i := i.castSucc) (k := i0.castSucc)
        (by simp [hi]),
      barFaceApp_of_middle (T := T) (R := R) (L := L) hi]
    simp only [barMuAtPos, fin_rev_castSucc]
    rw [← R.functor.map_comp, ← R.functor.map_comp,
      etaAtPos_castSucc_muAtPos_succ_of_le (T := T) n i0.rev j.rev h_le_rev X]

theorem barDegeneracy_of_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (h : i ≤ j.castSucc) :
    barDegeneracy (T := T) (R := R) (L := L) (n + 1) j.succ ≫
      barFace (T := T) (R := R) (L := L) (n + 1) i.castSucc =
    barFace (T := T) (R := R) (L := L) n i ≫
      barDegeneracy (T := T) (R := R) (L := L) n j := by
  ext a : 2
  exact barDegeneracyApp_of_le (T := T) (R := R) (L := L) (j := j) h a

end DegFaceOfLe

section DegFaceOfGt

variable {T : Monad C} {R : RightModule T D} {L : LeftModule A T}

theorem barDegeneracyApp_of_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (h : j.castSucc < i) (a : A) :
    (barDegeneracy (T := T) (R := R) (L := L) (n + 1) j.castSucc).app a ≫
      barFaceApp (T := T) (R := R) (L := L) (n + 1) i.succ a =
    barFaceApp (T := T) (R := R) (L := L) n i a ≫
      (barDegeneracy (T := T) (R := R) (L := L) n j).app a := by
  let X := L.functor.obj a
  have h_val : j.val < i.val := by
    have := Fin.lt_def.mp h
    simpa using this
  have hi_pos : 0 < i.val := by omega
  simp only [barDegeneracy, barEtaAtPos, fin_rev_castSucc]
  by_cases hi_last : i.val = n + 1
  · rw [barFaceApp_of_val_last (T := T) (R := R) (L := L) (i := i.succ) (by simp [hi_last]),
      barFaceApp_of_val_last (T := T) (R := R) (L := L) hi_last]
    exact leftAction_eta_succ (T := T) (R := R) (L := L) n j.rev a
  · obtain ⟨i0, hi⟩ := exists_fin_eq_val_add_one (n := n) (v := i.val) (by omega) (by omega)
    have h_lt_rev : i0.rev.val < j.rev.val := by
      simp only [Fin.val_rev]
      omega
    rw [barFaceApp_of_middle (T := T) (R := R) (L := L) (i := i.succ) (k := i0.succ)
        (by simp [hi]),
      barFaceApp_of_middle (T := T) (R := R) (L := L) hi]
    simp only [barMuAtPos, fin_rev_succ]
    rw [← R.functor.map_comp, ← R.functor.map_comp,
      etaAtPos_succ_muAtPos_castSucc_of_lt (T := T) n i0.rev j.rev h_lt_rev X]

theorem barDegeneracy_of_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (h : j.castSucc < i) :
    barDegeneracy (T := T) (R := R) (L := L) (n + 1) j.castSucc ≫
      barFace (T := T) (R := R) (L := L) (n + 1) i.succ =
    barFace (T := T) (R := R) (L := L) n i ≫
      barDegeneracy (T := T) (R := R) (L := L) n j := by
  ext a : 2
  exact barDegeneracyApp_of_gt (T := T) (R := R) (L := L) h a

end DegFaceOfGt

section BarData

variable {T : Monad C} {R : RightModule T D} {L : LeftModule A T}

noncomputable def barData (T : Monad C) (R : RightModule T D) (L : LeftModule A T) :
    SimplicialObject.Data (A ⥤ D) where
  obj := barObj T R L
  δ := fun {n} i => barFace (T := T) (R := R) (L := L) n i
  σ := fun {n} i => barDegeneracy (T := T) (R := R) (L := L) n i
  δ_comp_δ := fun {n} {i j} h => barFace_face (T := T) (R := R) (L := L) n i j h
  δ_comp_σ_of_le := fun {n} {i j} h =>
    barDegeneracy_of_le (T := T) (R := R) (L := L) (n := n) (i := i) (j := j) h
  δ_comp_σ_self := fun {n} {i} =>
    barDegeneracy_self (T := T) (R := R) (L := L) (n := n) (i := i)
  δ_comp_σ_succ := fun {n} {i} =>
    barDegeneracy_succ (T := T) (R := R) (L := L) (n := n) (i := i)
  δ_comp_σ_of_gt := fun {n} {i j} h =>
    barDegeneracy_of_gt (T := T) (R := R) (L := L) (n := n) (i := i) (j := j) h
  σ_comp_σ := fun {n} {i j} h =>
    barDegeneracy_sigma_sigma (T := T) (R := R) (L := L) (n := n) (i := i) (j := j) h

@[simp]
theorem barData_obj (T : Monad C) (R : RightModule T D) (L : LeftModule A T) :
    (barData T R L).obj = barObj T R L :=
  rfl

@[simp]
theorem barData_obj_n (T : Monad C) (R : RightModule T D) (L : LeftModule A T) (n : ℕ) :
    (barData T R L).obj n = barObj T R L n :=
  rfl

@[simp]
theorem barData_obj_obj (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    (n : ℕ) (a : A) :
    ((barData T R L).obj n).obj a = R.functor.obj ((monadPow T n).obj (L.functor.obj a)) :=
  rfl

@[simp]
theorem barData_obj_map (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n : ℕ} {a b : A} (f : a ⟶ b) :
    ((barData T R L).obj n).map f = R.functor.map ((monadPow T n).map (L.functor.map f)) :=
  rfl

@[simp]
theorem barData_δ (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n : ℕ} (i : Fin (n + 2)) :
    (barData T R L).δ i = barFace (T := T) (R := R) (L := L) n i :=
  rfl

@[simp]
theorem barData_δ_app (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n : ℕ} (i : Fin (n + 2)) (a : A) :
    ((barData T R L).δ i).app a = barFaceApp (T := T) (R := R) (L := L) n i a :=
  rfl

@[simp]
theorem barData_σ (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n : ℕ} (i : Fin (n + 1)) :
    (barData T R L).σ i = barDegeneracy (T := T) (R := R) (L := L) n i :=
  rfl

@[simp]
theorem barData_σ_app (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n : ℕ} (i : Fin (n + 1)) (a : A) :
    ((barData T R L).σ i).app a = R.functor.map (barEtaAtPos T n i (L.functor.obj a)) :=
  rfl

noncomputable def barGenRel (T : Monad C) (R : RightModule T D) (L : LeftModule A T) :
    SimplexCategoryGenRelᵒᵖ ⥤ (A ⥤ D) :=
  (barData T R L).toGenRelFunctor

@[simp]
theorem barGenRel_obj_op_mk (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    (n : ℕ) :
    (barGenRel T R L).obj (Opposite.op (SimplexCategoryGenRel.mk n)) = barObj T R L n :=
  rfl

theorem barGenRel_obj (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    (x : SimplexCategoryGenRelᵒᵖ) :
    (barGenRel T R L).obj x = barObj T R L (Opposite.unop x).len := by
  calc (barGenRel T R L).obj x
      = (barData T R L).obj (Opposite.unop x).len :=
        SimplicialObject.Data.toGenRelFunctor_obj (barData T R L) (x := x)
    _ = barObj T R L (Opposite.unop x).len := barData_obj_n T R L _

theorem barGenRel_map_δ_op (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n : ℕ} (i : Fin (n + 2)) :
    (barGenRel T R L).map (SimplexCategoryGenRel.δ (n := n) i).op =
      (barData T R L).δ i :=
  SimplicialObject.Data.toGenRelFunctor_map_δ_op (barData T R L) (n := n) i

theorem barGenRel_map_σ_op (T : Monad C) (R : RightModule T D) (L : LeftModule A T)
    {n : ℕ} (i : Fin (n + 1)) :
    (barGenRel T R L).map (SimplexCategoryGenRel.σ (n := n) i).op =
      (barData T R L).σ i :=
  SimplicialObject.Data.toGenRelFunctor_map_σ_op (barData T R L) (n := n) i

end BarData

section TwoSidedBar

variable {T : Monad C} {R : RightModule T D} {L : LeftModule A T}

/--
Cat-valued two-sided monadic bar as a thin instantiation of the generic `Data.toSimplicialObject`
transport.
-/
noncomputable def twoSidedBar (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) : SimplicialObject (A ⥤ D) :=
  (barData T R L).toSimplicialObject

@[simp]
theorem twoSidedBar_obj_op_mk (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) (n : ℕ) :
    (twoSidedBar T R L).obj (Opposite.op (SimplexCategory.mk n)) = barObj T R L n :=
  rfl

theorem twoSidedBar_obj (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) (Δ : SimplexCategoryᵒᵖ) :
    (twoSidedBar T R L).obj Δ = barObj T R L (Opposite.unop Δ).len := by
  have h := SimplicialObject.Data.toSimplicialObject_obj (barData T R L) (Δ := Δ)
  simp only [twoSidedBar] at h ⊢
  rw [h]
  rfl

@[simp]
theorem twoSidedBar_map_δ_op (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) {n : ℕ} (i : Fin (n + 2)) :
    (twoSidedBar T R L).map (SimplexCategory.δ i).op =
      barFace (T := T) (R := R) (L := L) n i := by
  have h := SimplicialObject.Data.toSimplicialObject_map_δ (barData T R L) (n := n) i
  simp only [twoSidedBar] at h ⊢
  rw [h]
  rfl

@[simp]
theorem twoSidedBar_map_σ_op (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) {n : ℕ} (i : Fin (n + 1)) :
    (twoSidedBar T R L).map (SimplexCategory.σ i).op =
      barDegeneracy (T := T) (R := R) (L := L) n i := by
  have h := SimplicialObject.Data.toSimplicialObject_map_σ (barData T R L) (n := n) i
  simp only [twoSidedBar] at h ⊢
  rw [h]
  rfl

@[simp]
theorem twoSidedBar_obj_obj (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) (n : ℕ) (a : A) :
    ((twoSidedBar T R L).obj (Opposite.op (SimplexCategory.mk n))).obj a =
      R.functor.obj ((monadPow T n).obj (L.functor.obj a)) :=
  rfl

@[simp]
theorem twoSidedBar_obj_map (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) {n : ℕ} {a b : A} (f : a ⟶ b) :
    ((twoSidedBar T R L).obj (Opposite.op (SimplexCategory.mk n))).map f =
      R.functor.map ((monadPow T n).map (L.functor.map f)) :=
  rfl

theorem twoSidedBar_obj_obj_Δ (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) (Δ : SimplexCategoryᵒᵖ) (a : A) :
    ((twoSidedBar T R L).obj Δ).obj a =
      R.functor.obj ((monadPow T (Opposite.unop Δ).len).obj (L.functor.obj a)) := by
  have h := twoSidedBar_obj T R L Δ
  cases h
  rfl

theorem twoSidedBar_obj_map_Δ (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) (Δ : SimplexCategoryᵒᵖ) {a b : A} (f : a ⟶ b) :
    ((twoSidedBar T R L).obj Δ).map f =
      R.functor.map ((monadPow T (Opposite.unop Δ).len).map (L.functor.map f)) := by
  have h := twoSidedBar_obj T R L Δ
  cases h
  rfl

@[simp]
theorem twoSidedBar_map_δ_op_app (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) {n : ℕ} (i : Fin (n + 2)) (a : A) :
    ((twoSidedBar T R L).map (SimplexCategory.δ i).op).app a =
      barFaceApp (T := T) (R := R) (L := L) n i a := by
  rw [twoSidedBar_map_δ_op]
  rfl

@[simp]
theorem twoSidedBar_map_σ_op_app (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) {n : ℕ} (i : Fin (n + 1)) (a : A) :
    ((twoSidedBar T R L).map (SimplexCategory.σ i).op).app a =
      R.functor.map (barEtaAtPos T n i (L.functor.obj a)) := by
  rw [twoSidedBar_map_σ_op]
  rfl

/--
Arbitrary simplex maps in the two-sided bar compute through `barGenRel`
after `fromSimplexCategory`.
-/
theorem twoSidedBar_map (T : Monad C) (R : RightModule T D)
    (L : LeftModule A T) {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') :
    (twoSidedBar T R L).map f =
      (barGenRel T R L).map (SimplexCategoryGenRel.fromSimplexCategory.op.map f) :=
  rfl

end TwoSidedBar

end Monad
end CategoryTheory
