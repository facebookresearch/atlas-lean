/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Exceptional periods of an E8 Coxeter element at two, three and five -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def c : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-1, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0, 0], ![-1, 0, 0, 1, 1, 0, 0, 0],
    ![-1, 0, 0, 0, 1, 0, 0, 0], ![-1, 0, 0, 1, 0, 1, 0, 0], ![-1, 0, 0, 1, 0, 0, 1, 0],
    ![-1, 0, 0, 1, 0, 0, 0, 1], ![-1, 0, 0, 1, 0, 0, 0, 0]]

private def gram : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![2, -1, 0, 0, 0, 0, 0, 0], ![-1, 2, -1, 0, 0, 0, 0, 0], ![0, -1, 2, -1, -1, 0, 0, 0],
    ![0, 0, -1, 2, 0, 0, 0, 0], ![0, 0, -1, 0, 2, -1, 0, 0], ![0, 0, 0, 0, -1, 2, -1, 0],
    ![0, 0, 0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, 0, 0, -1, 2]]

private def refl : Fin 8 → Matrix (Fin 8) (Fin 8) ℤ := fun i j k ↦
  (if j = k then 1 else 0) - (if j = i then gram i k else 0)

private def act (p : ℕ) (x : Fin 8 → ZMod p) : Fin 8 → ZMod p :=
  ((Int.castRingHom (ZMod p)).mapMatrix c).mulVec x

private abbrev Mat :=
  Matrix (Fin 8) (Fin 8) ℤ

private def partial0 : Mat :=
  ![![-1, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]

private theorem prod0 : refl 0 = partial0 := by decide +kernel

private def partial1 : Mat :=
  ![![-1, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]

private theorem prod1 : refl 1 * partial0 = partial1 := by decide +kernel

private def partial2 : Mat :=
  ![![-1, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0, 0], ![-1, 0, 0, 1, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]

private theorem prod2 : refl 2 * partial1 = partial2 := by decide +kernel

private def partial3 : Mat :=
  ![![-1, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0, 0], ![-1, 0, 0, 1, 1, 0, 0, 0],
    ![-1, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]

private theorem prod3 : refl 3 * partial2 = partial3 := by decide +kernel

private def partial4 : Mat :=
  ![![-1, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0, 0], ![-1, 0, 0, 1, 1, 0, 0, 0],
    ![-1, 0, 0, 0, 1, 0, 0, 0], ![-1, 0, 0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]

private theorem prod4 : refl 4 * partial3 = partial4 := by decide +kernel

private def partial5 : Mat :=
  ![![-1, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0, 0], ![-1, 0, 0, 1, 1, 0, 0, 0],
    ![-1, 0, 0, 0, 1, 0, 0, 0], ![-1, 0, 0, 1, 0, 1, 0, 0], ![-1, 0, 0, 1, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]

private theorem prod5 : refl 5 * partial4 = partial5 := by decide +kernel

private def partial6 : Mat :=
  ![![-1, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0, 0], ![-1, 0, 0, 1, 1, 0, 0, 0],
    ![-1, 0, 0, 0, 1, 0, 0, 0], ![-1, 0, 0, 1, 0, 1, 0, 0], ![-1, 0, 0, 1, 0, 0, 1, 0],
    ![-1, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 1]]

private theorem prod6 : refl 6 * partial5 = partial6 := by decide +kernel

private theorem prod7 : refl 7 * partial6 = c := by decide +kernel

private theorem productC :
    refl 7 * (refl 6 * (refl 5 * (refl 4 * (refl 3 * (refl 2 * (refl 1 * (refl 0))))))) = c :=
  by rw [prod0, prod1, prod2, prod3, prod4, prod5, prod6, prod7]

private def powR (p : ℕ) (a : Mat) :=
  (Int.castRingHom (ZMod p)).mapMatrix a

private def a1 : Mat :=
  c

private theorem p1 : c ^ 1 = a1 :=
  pow_one _

private def a2 : Mat :=
  ![![0, -1, 1, 0, 0, 0, 0, 0], ![0, -1, 0, 1, 1, 0, 0, 0], ![-1, -1, 0, 1, 1, 1, 0, 0],
    ![0, -1, 0, 1, 0, 1, 0, 0], ![-1, -1, 0, 1, 1, 0, 1, 0], ![-1, -1, 0, 1, 1, 0, 0, 1],
    ![-1, -1, 0, 1, 1, 0, 0, 0], ![0, -1, 0, 0, 1, 0, 0, 0]]

private theorem p2 : c ^ 2 = a2 := by
  change c ^ (1 + 1) = a2; rw [pow_add, p1]
  decide +kernel

private def a3 : Mat :=
  ![![0, 0, -1, 1, 1, 0, 0, 0], ![-1, 0, -1, 1, 1, 1, 0, 0], ![-1, -1, -1, 2, 1, 1, 1, 0],
    ![-1, 0, -1, 1, 1, 0, 1, 0], ![-1, -1, -1, 2, 1, 1, 0, 1], ![-1, -1, -1, 2, 1, 1, 0, 0],
    ![0, -1, -1, 1, 1, 1, 0, 0], ![0, 0, -1, 1, 0, 1, 0, 0]]

private theorem p3 : c ^ 3 = a3 := by
  change c ^ (2 + 1) = a3; rw [pow_add, p2, p1]
  decide +kernel

private def a5 : Mat :=
  ![![0, -1, 0, 1, 0, 0, 1, 0], ![-1, -1, -1, 2, 1, 0, 1, 1], ![-2, -2, -1, 3, 1, 1, 1, 1],
    ![-1, -1, -1, 2, 1, 0, 1, 0], ![-1, -2, -1, 2, 1, 1, 1, 1], ![-1, -1, -1, 2, 0, 1, 1, 1],
    ![-1, -1, 0, 1, 0, 0, 1, 1], ![0, -1, 0, 1, 0, 0, 0, 1]]

private theorem p5 : c ^ 5 = a5 := by
  change c ^ (3 + 2) = a5; rw [pow_add, p3, p2]
  decide +kernel

private def a6 : Mat :=
  ![![-1, 0, -1, 1, 1, 0, 0, 1], ![-2, -1, -1, 2, 1, 1, 0, 1], ![-2, -2, -2, 3, 2, 1, 1, 1],
    ![-1, -1, -1, 1, 1, 1, 0, 1], ![-2, -1, -2, 3, 1, 1, 1, 1], ![-2, -1, -1, 2, 1, 0, 1, 1],
    ![-1, -1, -1, 2, 1, 0, 0, 1], ![-1, 0, -1, 1, 1, 0, 0, 0]]

private theorem p6 : c ^ 6 = a6 := by
  change c ^ (3 + 3) = a6; rw [pow_add, p3]
  decide +kernel

private def a10 : Mat :=
  ![![-1, -1, 0, 1, 0, 0, 1, 0], ![-1, -2, -1, 2, 1, 0, 1, 1], ![-2, -2, -2, 3, 1, 1, 1, 1],
    ![-1, -1, -1, 1, 1, 0, 1, 0], ![-1, -2, -1, 2, 0, 1, 1, 1], ![-1, -1, -1, 2, 0, 0, 1, 1],
    ![-1, -1, 0, 1, 0, 0, 0, 1], ![0, -1, 0, 1, 0, 0, 0, 0]]

private theorem p10 : c ^ 10 = a10 := by
  change c ^ (5 + 5) = a10; rw [pow_add, p5]
  decide +kernel

private def a15 : Mat :=
  ![![-1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, -1]]

private theorem p15 : c ^ 15 = a15 := by
  change c ^ (10 + 5) = a15; rw [pow_add, p10, p5]
  decide +kernel

private theorem period30 : c ^ 30 = 1 := by
  change c ^ (15 + 15) = 1; rw [pow_add, p15]
  decide +kernel

private theorem iter (p n : ℕ) (x : Fin 8 → ZMod p) :
    (act p)^[n] x = (powR p (c ^ n)).mulVec x := by
  induction n with
  | zero => simp [powR]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']; unfold act powR
    rw [map_mul, Matrix.mulVec_mulVec]

private theorem fix (p d : ℕ) (x : Fin 8 → ZMod p) :
    Function.IsPeriodicPt (act p) d x ↔ (powR p (c ^ d - 1)).mulVec x = 0 := by
  change (act p)^[d] x = x ↔ _; rw [iter]; unfold powR;
  rw [map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

private theorem always (p : ℕ) (x : Fin 8 → ZMod p) : Function.IsPeriodicPt (act p) 30 x := by
  rw [fix, period30, sub_self, powR, map_zero, Matrix.zero_mulVec]

private theorem zeroP (p : ℕ) : Function.minimalPeriod (act p) 0 = 1 := by
  have h : Function.IsPeriodicPt (act p) 1 0 := by rw [fix, Matrix.mulVec_zero]
  exact Nat.dvd_one.mp h.minimalPeriod_dvd

private theorem noFix {F : Type*} [CommRing F] {m c : Matrix (Fin 8) (Fin 8) F}
    (inv : c * m = 1) (x : Fin 8 → F) (h : m.mulVec x = 0) : x = 0 := by
  have he := congrArg c.mulVec h;
  rw [Matrix.mulVec_mulVec, inv, Matrix.one_mulVec, Matrix.mulVec_zero] at he; exact he

private theorem kernelSize {F : Type*} [CommRing F] [Fintype F] {k : ℕ}
    (m : Matrix (Fin 8) (Fin 8) F) (u : Matrix (Fin 8) (Fin k) F)
    (r : Matrix (Fin k) (Fin 8) F) (v : Matrix (Fin 8) (Fin 8) F) (hu : m * u = 0)
    (hr : r * u = 1) (hv : u * r + v * m = 1) :
    Nat.card { x : Fin 8 → F // m.mulVec x = 0 } = Fintype.card F ^ k := by
  classical
  let f : (Fin k → F) → { x : Fin 8 → F // m.mulVec x = 0 } := fun y ↦
    ⟨u.mulVec y, by rw [Matrix.mulVec_mulVec, hu, Matrix.zero_mulVec]⟩
  have h : Function.Bijective f := by
    constructor
    · intro x y e; have e' : u.mulVec x = u.mulVec y := congrArg Subtype.val e;
      have t := congrArg r.mulVec e';
      simpa only [Matrix.mulVec_mulVec, hr, Matrix.one_mulVec] using t
    · intro ⟨x, hx⟩; refine ⟨r.mulVec x, Subtype.ext ?_⟩; change u.mulVec (r.mulVec x) = x
      have z := congrArg (fun b : Matrix (Fin 8) (Fin 8) F ↦ b.mulVec x) hv
      simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, add_zero,
        Matrix.one_mulVec] using z
  rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective h, Fintype.card_fun,
    Fintype.card_fin]

open Classical in
private theorem tally {V : Type*} [Zero V] [Fintype V] (f : V → V) (s m : ℕ)
    (h0 : Function.minimalPeriod f 0 = 1) (hs : 1 < s) (hl : s < 30)
    (hc : ∀ x : V, x ≠ 0 → Function.minimalPeriod f x = s ∨ Function.minimalPeriod f x = 30)
    (hcard : Nat.card { x : V // Function.IsPeriodicPt f s x } = m) :
    ∀ d : ℕ,
      Nat.card { x : V // Function.minimalPeriod f x = d } =
        (if d = 1 then 1
        else if d = s then m - 1 else if d = 30 then Fintype.card V - m else 0) := by
  classical
  let fixed : Finset V := univ.filter (fun x ↦ Function.IsPeriodicPt f s x)
  have fm : fixed.card = m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    exact hcard
  have cf (x : V) : x ∈ fixed ↔ Function.minimalPeriod f x ∣ s := by
    simp [fixed, Function.isPeriodicPt_iff_minimalPeriod_dvd]
  have z : 0 ∈ fixed := by rw [cf, h0]; exact one_dvd _
  have ne : ¬30 ∣ s := by intro h; have l := Nat.le_of_dvd (by omega) h; omega
  have single : univ.filter (fun x : V ↦ Function.minimalPeriod f x = 1) = ({0} : Finset V) := by
    ext x; by_cases hx : x = 0
    · subst x; simp only [mem_filter, mem_univ, true_and, mem_singleton, h0]
    · simp only [mem_filter, mem_univ, true_and, mem_singleton]; constructor
      · intro e; rcases hc x hx with h | h <;> omega
      · exact fun e ↦ False.elim (hx e)
  have small : univ.filter (fun x : V ↦ Function.minimalPeriod f x = s) = fixed.erase 0 := by
    ext x; by_cases hx : x = 0
    · subst x; simp [h0, show 1 ≠ s by omega]
    · rcases hc x hx with h | h <;> simp [h, hx, cf, ne, show 30 ≠ s by omega]
  have big : univ.filter (fun x : V ↦ Function.minimalPeriod f x = 30) = univ \ fixed := by
    ext x; by_cases hx : x = 0
    · subst x; simp [h0, z]
    · rcases hc x hx with h | h <;> simp [h, cf, ne, show s ≠ 30 by omega]
  intro d; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; split_ifs with d1 ds dl
  · subst d; rw [single, card_singleton]
  · subst d; rw [small, card_erase_of_mem z, fm]
  · subst d; rw [big, card_sdiff_of_subset (subset_univ _), card_univ, fm]
  · apply card_eq_zero.mpr; ext x; by_cases hx : x = 0
    · subst x; simp [h0, Ne.symm d1]
    · rcases hc x hx with h | h <;> simp [h, Ne.symm ds, Ne.symm dl]

private theorem b2d3 (x : Fin 8 → ZMod 2) (h : Function.IsPeriodicPt (act 2) 3 x) : x = 0 := by
  rw [fix, p3] at h
  let inv : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
    ![![1, 0, 0, 0, 1, 1, 0, 1], ![1, 1, 0, 1, 1, 0, 1, 1], ![1, 1, 1, 1, 0, 0, 0, 0],
      ![0, 1, 0, 1, 1, 1, 1, 1], ![1, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 1, 0, 1, 1],
      ![1, 1, 0, 0, 1, 1, 1, 1], ![1, 0, 1, 1, 0, 1, 0, 1]]
  have eq : inv * (powR 2 (a3 - 1)) = 1 := by decide +kernel
  exact noFix eq x h

private theorem b2d5 (x : Fin 8 → ZMod 2) (h : Function.IsPeriodicPt (act 2) 5 x) : x = 0 := by
  rw [fix, p5] at h
  let inv : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
    ![![0, 1, 0, 1, 0, 0, 1, 0], ![1, 1, 1, 0, 1, 0, 1, 1], ![0, 0, 1, 1, 1, 1, 1, 1],
      ![1, 1, 1, 0, 1, 0, 1, 0], ![1, 0, 1, 0, 1, 1, 1, 1], ![1, 1, 1, 0, 0, 1, 1, 1],
      ![1, 1, 0, 1, 0, 0, 1, 1], ![0, 1, 0, 1, 0, 0, 0, 1]]
  have eq : inv * (powR 2 (a5 - 1)) = 1 := by decide +kernel
  exact noFix eq x h

private theorem b2d15 (x : Fin 8 → ZMod 2) : Function.IsPeriodicPt (act 2) 15 x := by
  rw [fix, p15]; have az : powR 2 (a15 - 1) = 0 := by decide +kernel
  rw [az, Matrix.zero_mulVec]

private theorem choices2 (x : Fin 8 → ZMod 2) (hx : x ≠ 0) :
    Function.minimalPeriod (act 2) x = 15 ∨ Function.minimalPeriod (act 2) x = 30 := by
  let d := Function.minimalPeriod (act 2) x
  have div : d ∣ 15 := (b2d15 x).minimalPeriod_dvd
  have l := Nat.le_of_dvd (by decide : 0 < 15) div
  have h1 : ¬d ∣ 3 := fun z ↦ hx (b2d3 x (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr z))
  have h2 : ¬d ∣ 5 := fun z ↦ hx (b2d5 x (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr z))
  exact
    (by decide +kernel :
        ∀ v : Fin 31, v.val ∣ 15 → ¬v.val ∣ 3 → ¬v.val ∣ 5 → v.val = 15 ∨ v.val = 30)
      ⟨d, by omega⟩ div h1 h2

private theorem b3d6 (x : Fin 8 → ZMod 3) (h : Function.IsPeriodicPt (act 3) 6 x) : x = 0 := by
  rw [fix, p6] at h
  let inv : Matrix (Fin 8) (Fin 8) (ZMod 3) :=
    ![![2, 0, 2, 1, 2, 2, 0, 0], ![2, 2, 2, 1, 2, 1, 2, 0], ![2, 2, 1, 2, 2, 1, 1, 2],
      ![2, 0, 2, 2, 2, 0, 1, 0], ![2, 2, 2, 0, 0, 1, 0, 1], ![1, 2, 2, 0, 2, 2, 0, 0],
      ![0, 1, 2, 2, 2, 1, 1, 0], ![0, 0, 1, 2, 1, 1, 0, 1]]
  have eq : inv * (powR 3 (a6 - 1)) = 1 := by decide +kernel
  exact noFix eq x h

private theorem b3d15 (x : Fin 8 → ZMod 3) (h : Function.IsPeriodicPt (act 3) 15 x) : x = 0 := by
  rw [fix, p15] at h
  let inv : Matrix (Fin 8) (Fin 8) (ZMod 3) :=
    ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]
  have eq : inv * (powR 3 (a15 - 1)) = 1 := by decide +kernel
  exact noFix eq x h

private theorem b3d10 :
    Nat.card { x : Fin 8 → ZMod 3 // Function.IsPeriodicPt (act 3) 10 x } = 81 := by
  simp_rw [fix, p10]
  let u : Matrix (Fin 8) (Fin 4) (ZMod 3) :=
    ![![0, 0, 2, 2], ![2, 2, 0, 0], ![2, 1, 2, 1], ![2, 2, 0, 1], ![1, 0, 0, 0],
      ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let r : Matrix (Fin 4) (Fin 8) (ZMod 3) :=
    ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1]]
  let v : Matrix (Fin 8) (Fin 8) (ZMod 3) :=
    ![![1, 1, 0, 2, 0, 0, 0, 0], ![2, 2, 1, 1, 0, 0, 0, 0], ![0, 0, 2, 2, 0, 0, 0, 0],
      ![2, 1, 1, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]
  have one : r * u = 1 := by decide +kernel
  have two : (powR 3 (a10 - 1)) * u = 0 := by decide +kernel
  have three : u * r + v * (powR 3 (a10 - 1)) = 1 := by decide +kernel
  exact (kernelSize (powR 3 (a10 - 1)) u r v two one three).trans (by rw [ZMod.card]; rfl)

private theorem choices3 (x : Fin 8 → ZMod 3) (hx : x ≠ 0) :
    Function.minimalPeriod (act 3) x = 10 ∨ Function.minimalPeriod (act 3) x = 30 := by
  let d := Function.minimalPeriod (act 3) x
  have div : d ∣ 30 := (always 3 x).minimalPeriod_dvd
  have l := Nat.le_of_dvd (by decide : 0 < 30) div
  have h1 : ¬d ∣ 6 := fun z ↦ hx (b3d6 x (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr z))
  have h2 : ¬d ∣ 15 := fun z ↦
    hx (b3d15 x (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr z))
  exact
    (by decide +kernel :
        ∀ v : Fin 31, v.val ∣ 30 → ¬v.val ∣ 6 → ¬v.val ∣ 15 → v.val = 10 ∨ v.val = 30)
      ⟨d, by omega⟩ div h1 h2

private theorem b5d10 (x : Fin 8 → ZMod 5) (h : Function.IsPeriodicPt (act 5) 10 x) : x = 0 := by
  rw [fix, p10] at h
  let inv : Matrix (Fin 8) (Fin 8) (ZMod 5) :=
    ![![3, 2, 0, 3, 0, 0, 3, 0], ![2, 0, 2, 1, 3, 0, 3, 3], ![4, 4, 0, 4, 3, 3, 3, 3],
      ![2, 2, 2, 4, 3, 0, 3, 0], ![2, 4, 2, 1, 1, 3, 3, 3], ![2, 2, 2, 1, 0, 1, 3, 3],
      ![2, 2, 0, 3, 0, 0, 1, 3], ![0, 2, 0, 3, 0, 0, 0, 1]]
  have eq : inv * (powR 5 (a10 - 1)) = 1 := by decide +kernel
  exact noFix eq x h

private theorem b5d15 (x : Fin 8 → ZMod 5) (h : Function.IsPeriodicPt (act 5) 15 x) : x = 0 := by
  rw [fix, p15] at h
  let inv : Matrix (Fin 8) (Fin 8) (ZMod 5) :=
    ![![2, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0],
      ![0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0],
      ![0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 2]]
  have eq : inv * (powR 5 (a15 - 1)) = 1 := by decide +kernel
  exact noFix eq x h

private def f5u : Matrix (Fin 8) (Fin 2) (ZMod 5) :=
  ![![0, 2], ![3, 1], ![1, 3], ![4, 4], ![2, 2], ![2, 3], ![1, 0], ![0, 1]]

private def f5r : Matrix (Fin 2) (Fin 8) (ZMod 5) :=
  ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]

private def f5v : Matrix (Fin 8) (Fin 8) (ZMod 5) :=
  ![![1, 0, 3, 2, 1, 1, 0, 0], ![4, 0, 4, 3, 3, 0, 0, 0], ![3, 1, 0, 4, 2, 2, 0, 0],
    ![0, 3, 1, 2, 2, 3, 0, 0], ![1, 3, 0, 1, 2, 1, 0, 0], ![2, 3, 2, 4, 4, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]

private theorem cert5one : f5r * f5u = 1 := by decide +kernel

private theorem cert5two : (powR 5 (a6 - 1)) * f5u = 0 := by decide +kernel

private theorem cert5three : f5u * f5r + f5v * (powR 5 (a6 - 1)) = 1 := by decide +kernel

private theorem fixedKernelFive :
    Nat.card { x : Fin 8 → ZMod 5 // (powR 5 (a6 - 1)).mulVec x = 0 } = 25 := by
  have h :=
    kernelSize (F := ZMod 5) (k := 2) (powR 5 (a6 - 1)) f5u f5r f5v cert5two cert5one
      cert5three
  rw [ZMod.card] at h; exact h

private theorem b5d6 :
    Nat.card { x : Fin 8 → ZMod 5 // Function.IsPeriodicPt (act 5) 6 x } = 25 := by
  have he (x : Fin 8 → ZMod 5) :
    Function.IsPeriodicPt (act 5) 6 x ↔ (powR 5 (a6 - 1)).mulVec x = 0 := by rw [fix, p6]
  exact (Nat.card_congr (Equiv.subtypeEquivRight he)).trans fixedKernelFive

private theorem choices5 (x : Fin 8 → ZMod 5) (hx : x ≠ 0) :
    Function.minimalPeriod (act 5) x = 6 ∨ Function.minimalPeriod (act 5) x = 30 := by
  let d := Function.minimalPeriod (act 5) x
  have div : d ∣ 30 := (always 5 x).minimalPeriod_dvd
  have l := Nat.le_of_dvd (by decide : 0 < 30) div
  have h1 : ¬d ∣ 10 := fun z ↦
    hx (b5d10 x (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr z))
  have h2 : ¬d ∣ 15 := fun z ↦
    hx (b5d15 x (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr z))
  exact
    (by decide +kernel :
        ∀ v : Fin 31, v.val ∣ 30 → ¬v.val ∣ 10 → ¬v.val ∣ 15 → v.val = 6 ∨ v.val = 30)
      ⟨d, by omega⟩ div h1 h2

open Classical in
private theorem count2 :
    Nat.card { x : Fin 8 → ZMod 2 // Function.IsPeriodicPt (act 2) 15 x } = 256 := by
  classical rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp [b2d15, ZMod.card]

open Classical in
/-- **Exceptional periods of an E8 Coxeter element at two, three and five**

Apply the eight simple-root reflections of $E_8$ in Cohn’s order, from 1 to 8. The integral
transformation $C$ has thirtieth power equal to the identity. Each reflection replaces the
coefficient of its own simple root by the sum at neighboring roots minus that coefficient.

Modulo two, all 255 nonzero vectors have least period 15. Modulo three, 80 nonzero vectors
have period 10 and 6480 have period 30; modulo five, 24 have period 6 and 390600 have
period 30. Zero has period one in each case. This gives respectively 17 nonzero cycles;
8 and 216 cycles; and 4 and 13020 cycles. Including zero, the spaces of period dividing
10 over the field of three elements and 6 over the field of five elements have cardinalities
81 and 25, hence dimensions four and two.

Source: Henry Cohn,
[A conceptual breakthrough in sphere packing](https://arxiv.org/pdf/1611.01685v1#page=9),
arXiv:1611.01685v1 (2016), §3, (3.1) on p. 8 and the reflections after Proposition 3.1 on p. 9.
The ordered product and its residue-class periods are derived here. -/
public theorem exceptional_periods_of_an_e8_coxeter_element_at_two_three_and_five :
    let c : Matrix (Fin 8) (Fin 8) ℤ :=
      ![![-1, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0, 0], ![-1, 0, 0, 1, 1, 0, 0, 0],
        ![-1, 0, 0, 0, 1, 0, 0, 0], ![-1, 0, 0, 1, 0, 1, 0, 0], ![-1, 0, 0, 1, 0, 0, 1, 0],
        ![-1, 0, 0, 1, 0, 0, 0, 1], ![-1, 0, 0, 1, 0, 0, 0, 0]]
    let gram : Matrix (Fin 8) (Fin 8) ℤ :=
      ![![2, -1, 0, 0, 0, 0, 0, 0], ![-1, 2, -1, 0, 0, 0, 0, 0], ![0, -1, 2, -1, -1, 0, 0, 0],
        ![0, 0, -1, 2, 0, 0, 0, 0], ![0, 0, -1, 0, 2, -1, 0, 0], ![0, 0, 0, 0, -1, 2, -1, 0],
        ![0, 0, 0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, 0, 0, -1, 2]]
    let refl : Fin 8 → Matrix (Fin 8) (Fin 8) ℤ := fun i j k ↦
      (if j = k then 1 else 0) - (if j = i then gram i k else 0)
    let act (p : ℕ) (x : Fin 8 → ZMod p) : Fin 8 → ZMod p :=
      ((Int.castRingHom (ZMod p)).mapMatrix c).mulVec x
    (refl 7 * (refl 6 * (refl 5 * (refl 4 * (refl 3 * (refl 2 * (refl 1 * (refl 0))))))) =
        c) ∧
      c ^ 30 = 1 ∧
        ((∀ x : Fin 8 → ZMod 2,
              x ≠ 0 →
                Function.minimalPeriod (act 2) x = 15 ∨
                  Function.minimalPeriod (act 2) x = 30) ∧
            (∀ d : ℕ,
              Nat.card { x : Fin 8 → ZMod 2 // Function.minimalPeriod (act 2) x = d } =
                (if d = 1 then 1 else if d = 15 then 255 else if d = 30 then 0 else 0))) ∧
          ((∀ x : Fin 8 → ZMod 3,
                x ≠ 0 →
                  Function.minimalPeriod (act 3) x = 10 ∨
                    Function.minimalPeriod (act 3) x = 30) ∧
              (∀ d : ℕ,
                Nat.card { x : Fin 8 → ZMod 3 // Function.minimalPeriod (act 3) x = d } =
                  (if d = 1 then 1 else if d = 10 then 80 else if d = 30 then 6480 else 0))) ∧
            ((∀ x : Fin 8 → ZMod 5,
                x ≠ 0 →
                  Function.minimalPeriod (act 5) x = 6 ∨
                    Function.minimalPeriod (act 5) x = 30) ∧
              (∀ d : ℕ,
                Nat.card { x : Fin 8 → ZMod 5 // Function.minimalPeriod (act 5) x = d } =
                  (if d = 1 then 1
                  else if d = 6 then 24 else if d = 30 then 390600 else 0))) := by
  intro c gram refl act
  have ea : act = MetaMathlibExt.act := rfl
  rw [ea]
  refine ⟨productC, period30, ⟨choices2, ?_⟩, ⟨choices3, ?_⟩, ⟨choices5, ?_⟩⟩
  · intro d;
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.reducePow,
      Nat.reduceSub] using
      tally (MetaMathlibExt.act 2) 15 256 (zeroP 2) (by decide) (by decide) choices2 count2 d
  · intro d;
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.reducePow,
      Nat.reduceSub] using
      tally (MetaMathlibExt.act 3) 10 81 (zeroP 3) (by decide) (by decide) choices3 b3d10 d
  · intro d;
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.reducePow,
      Nat.reduceSub] using
      tally (MetaMathlibExt.act 5) 6 25 (zeroP 5) (by decide) (by decide) choices5 b5d6 d

end MetaMathlibExt
