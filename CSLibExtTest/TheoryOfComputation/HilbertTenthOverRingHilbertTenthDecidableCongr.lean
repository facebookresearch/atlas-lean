/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.HilbertTenthOverRingHilbertTenthDecidableCongr
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Computability.PartrecCode
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tests for Hilbert's tenth problem over a ring does not depend on the coding

Concrete distinct codings for `ZMod 2`, their mutual conversions, both
directions of the independence iff on that instance, and transitivity of
decidability across three codings.

Source: B. Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's
tenth problem over rings of algebraic integers*, ANTS-V, LNCS 2369, Springer, 2002, pp. 33–42,
introduction (arXiv:math/0204001); K. Eisenträger and A. Shlapentokh, *Hilbert's tenth problem
over function fields of positive characteristic not containing the algebraic closure of a finite
field*, J. Eur. Math. Soc. 19 (2017), 2103–2138, introduction (arXiv:1306.2669); J. Koenigsmann,
*Undecidability in number theory*, in Model Theory in Algebra, Analysis and Arithmetic, LNM 2111,
Springer, 2014, pp. 159–195, §§3, 5 (arXiv:1309.0441).
-/

set_option autoImplicit false

namespace CSLibExtTest.TheoryOfComputation.HilbertTenthOverRingHilbertTenthDecidableCongr

open Cslib.Decidability.HilbertTenth
open Cslib.HilbertTenthOverRingWanted

private def E1val : ℕ → Option ↥(⊤ : Subring (ZMod 2)) :=
  fun c => some ⟨(c : ZMod 2), Subring.mem_top _⟩

private def E1 : Coding ↥(⊤ : Subring (ZMod 2)) where
  val := E1val
  surjective := by
    intro a
    refine ⟨(a : ZMod 2).val, ?_⟩
    simp only [E1val]
    have hcast : (((a : ZMod 2).val : ℕ) : ZMod 2) = (a : ZMod 2) :=
      ZMod.natCast_zmod_val _
    have hsub :
        (⟨(((a : ZMod 2).val : ℕ) : ZMod 2), Subring.mem_top _⟩ :
          ↥(⊤ : Subring (ZMod 2))) = a := by
      apply Subtype.ext
      simp [hcast]
    exact congrArg some hsub
  computable_eq := by
    have hmod1 : Primrec₂ (fun (c d : ℕ) => c % 2) :=
      Primrec.nat_mod.comp₂ Primrec₂.left (Primrec₂.const 2)
    have hmod2 : Primrec₂ (fun (c d : ℕ) => d % 2) :=
      Primrec.nat_mod.comp₂ Primrec₂.right (Primrec₂.const 2)
    have hrel : PrimrecRel (fun (x y : ℕ) => x = y) := Primrec.eq
    have hdec : Primrec₂ (fun (c d : ℕ) => decide (c % 2 = d % 2)) :=
      (hrel.comp₂ hmod1 hmod2).decide
    have hcomp : Computable₂ (fun (c d : ℕ) => decide (c % 2 = d % 2)) :=
      hdec.to_comp
    refine ⟨_, hcomp.partrec₂, fun c d a b ha hb => ?_⟩
    simp only [E1val, Option.some.injEq] at ha hb
    refine ⟨decide (c % 2 = d % 2), Part.mem_some _, ?_⟩
    have ha' : (a : ZMod 2) = (c : ZMod 2) :=
      congrArg Subtype.val ha.symm
    have hb' : (b : ZMod 2) = (d : ZMod 2) :=
      congrArg Subtype.val hb.symm
    have hab : (a = b) ↔ ((c : ZMod 2) = (d : ZMod 2)) := by
      constructor
      · intro h
        rw [← ha', ← hb', h]
      · intro h
        apply Subtype.ext
        simp [ha', hb', h]
    have hmod : ((c : ZMod 2) = (d : ZMod 2)) ↔ c % 2 = d % 2 := by
      constructor
      · intro h
        have h1 : (c : ZMod 2).val = (d : ZMod 2).val := by rw [h]
        rwa [ZMod.val_natCast, ZMod.val_natCast] at h1
      · intro h
        have h2 : (2 : ZMod 2) = 0 := by decide
        have hc : (c : ZMod 2) = ((c % 2 : ℕ) : ZMod 2) := by
          conv_lhs => rw [← Nat.div_add_mod c 2]
          simp [Nat.cast_add, Nat.cast_mul, h2]
        have hd : (d : ZMod 2) = ((d % 2 : ℕ) : ZMod 2) := by
          conv_lhs => rw [← Nat.div_add_mod d 2]
          simp [Nat.cast_add, Nat.cast_mul, h2]
        rw [hc, hd, h]
    simp [hab, hmod]
  computable_add := by
    have hadd : Primrec₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add
    have hcomp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := hadd.to_comp
    refine ⟨_, hcomp.partrec₂, fun c d a b ha hb => ?_⟩
    simp only [E1val, Option.some.injEq] at ha hb
    refine ⟨c + d, Part.mem_some _, ?_⟩
    simp only [E1val]
    have ha' : (a : ZMod 2) = (c : ZMod 2) :=
      congrArg Subtype.val ha.symm
    have hb' : (b : ZMod 2) = (d : ZMod 2) :=
      congrArg Subtype.val hb.symm
    have hcast : (((c + d : ℕ) : ZMod 2)) = (a : ZMod 2) + (b : ZMod 2) := by
      simp [Nat.cast_add, ← ha', ← hb']
    have hsub :
        (⟨(((c + d : ℕ) : ZMod 2)), Subring.mem_top _⟩ :
          ↥(⊤ : Subring (ZMod 2))) = a + b := by
      apply Subtype.ext
      simp [hcast, Subring.coe_add]
    exact congrArg some hsub
  computable_mul := by
    have hmul : Primrec₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul
    have hcomp : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := hmul.to_comp
    refine ⟨_, hcomp.partrec₂, fun c d a b ha hb => ?_⟩
    simp only [E1val, Option.some.injEq] at ha hb
    refine ⟨c * d, Part.mem_some _, ?_⟩
    simp only [E1val]
    have ha' : (a : ZMod 2) = (c : ZMod 2) :=
      congrArg Subtype.val ha.symm
    have hb' : (b : ZMod 2) = (d : ZMod 2) :=
      congrArg Subtype.val hb.symm
    have hcast : (((c * d : ℕ) : ZMod 2)) = (a : ZMod 2) * (b : ZMod 2) := by
      simp [Nat.cast_mul, ← ha', ← hb']
    have hsub :
        (⟨(((c * d : ℕ) : ZMod 2)), Subring.mem_top _⟩ :
          ↥(⊤ : Subring (ZMod 2))) = a * b := by
      apply Subtype.ext
      simp [hcast, Subring.coe_mul]
    exact congrArg some hsub

private def E2val : ℕ → Option ↥(⊤ : Subring (ZMod 2)) :=
  fun c => some ⟨(((c + 1 : ℕ)) : ZMod 2), Subring.mem_top _⟩

private def E2 : Coding ↥(⊤ : Subring (ZMod 2)) where
  val := E2val
  surjective := by
    intro a
    refine ⟨(a : ZMod 2).val + 1, ?_⟩
    simp only [E2val]
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hcast :
        ((((a : ZMod 2).val + 1 + 1 : ℕ)) : ZMod 2) = (a : ZMod 2) := by
      have hval : (((a : ZMod 2).val : ℕ) : ZMod 2) = (a : ZMod 2) :=
        ZMod.natCast_zmod_val _
      have hadd : ((((a : ZMod 2).val + 1 + 1 : ℕ)) : ZMod 2) =
          (((a : ZMod 2).val : ℕ) : ZMod 2) + 2 := by
        simp [Nat.cast_add, Nat.add_assoc]
      rw [hadd, hval, h2, add_zero]
    have hsub :
        (⟨((((a : ZMod 2).val + 1 + 1 : ℕ)) : ZMod 2),
          Subring.mem_top _⟩ : ↥(⊤ : Subring (ZMod 2))) = a := by
      apply Subtype.ext
      simp [hcast]
    exact congrArg some hsub
  computable_eq := by
    have hmod1 : Primrec₂ (fun (c d : ℕ) => c % 2) :=
      Primrec.nat_mod.comp₂ Primrec₂.left (Primrec₂.const 2)
    have hmod2 : Primrec₂ (fun (c d : ℕ) => d % 2) :=
      Primrec.nat_mod.comp₂ Primrec₂.right (Primrec₂.const 2)
    have hrel : PrimrecRel (fun (x y : ℕ) => x = y) := Primrec.eq
    have hdec : Primrec₂ (fun (c d : ℕ) => decide (c % 2 = d % 2)) :=
      (hrel.comp₂ hmod1 hmod2).decide
    have hcomp : Computable₂ (fun (c d : ℕ) => decide (c % 2 = d % 2)) :=
      hdec.to_comp
    refine ⟨_, hcomp.partrec₂, fun c d a b ha hb => ?_⟩
    simp only [E2val, Option.some.injEq] at ha hb
    refine ⟨decide (c % 2 = d % 2), Part.mem_some _, ?_⟩
    have ha' : (a : ZMod 2) = (((c + 1 : ℕ)) : ZMod 2) :=
      congrArg Subtype.val ha.symm
    have hb' : (b : ZMod 2) = (((d + 1 : ℕ)) : ZMod 2) :=
      congrArg Subtype.val hb.symm
    have hab :
        (a = b) ↔
          ((((c + 1 : ℕ)) : ZMod 2) = (((d + 1 : ℕ)) : ZMod 2)) := by
      constructor
      · intro h
        rw [← ha', ← hb', h]
      · intro h
        apply Subtype.ext
        simp [ha', hb', h]
    have hmod : ((c : ZMod 2) = (d : ZMod 2)) ↔ c % 2 = d % 2 := by
      constructor
      · intro h
        have h1 : (c : ZMod 2).val = (d : ZMod 2).val := by rw [h]
        rwa [ZMod.val_natCast, ZMod.val_natCast] at h1
      · intro h
        have h2 : (2 : ZMod 2) = 0 := by decide
        have hc : (c : ZMod 2) = ((c % 2 : ℕ) : ZMod 2) := by
          conv_lhs => rw [← Nat.div_add_mod c 2]
          simp [Nat.cast_add, Nat.cast_mul, h2]
        have hd : (d : ZMod 2) = ((d % 2 : ℕ) : ZMod 2) := by
          conv_lhs => rw [← Nat.div_add_mod d 2]
          simp [Nat.cast_add, Nat.cast_mul, h2]
        rw [hc, hd, h]
    simp [hab, hmod, Nat.cast_add]
  computable_add := by
    have hadd : Primrec₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add
    have hfn : Primrec₂ (fun (c d : ℕ) => c + d + 1) :=
      Primrec.succ.comp₂ hadd
    have hcomp : Computable₂ (fun (c d : ℕ) => c + d + 1) := hfn.to_comp
    refine ⟨_, hcomp.partrec₂, fun c d a b ha hb => ?_⟩
    simp only [E2val, Option.some.injEq] at ha hb
    refine ⟨c + d + 1, Part.mem_some _, ?_⟩
    simp only [E2val]
    have ha' : (a : ZMod 2) = (((c + 1 : ℕ)) : ZMod 2) :=
      congrArg Subtype.val ha.symm
    have hb' : (b : ZMod 2) = (((d + 1 : ℕ)) : ZMod 2) :=
      congrArg Subtype.val hb.symm
    have hcast : ((((c + d + 1 + 1 : ℕ))) : ZMod 2) =
        (a : ZMod 2) + (b : ZMod 2) := by
      simp [Nat.cast_add, ha', hb']
      ring
    have hsub :
        (⟨((((c + d + 1 + 1 : ℕ))) : ZMod 2), Subring.mem_top _⟩ :
          ↥(⊤ : Subring (ZMod 2))) = a + b := by
      apply Subtype.ext
      simp [hcast, Subring.coe_add]
    exact congrArg some hsub
  computable_mul := by
    have hsucc1 : Primrec₂ (fun (c d : ℕ) => c + 1) :=
      Primrec.succ.comp₂ Primrec₂.left
    have hsucc2 : Primrec₂ (fun (c d : ℕ) => d + 1) :=
      Primrec.succ.comp₂ Primrec₂.right
    have hmul : Primrec₂ (fun (c d : ℕ) => (c + 1) * (d + 1)) :=
      Primrec.nat_mul.comp₂ hsucc1 hsucc2
    have hfn : Primrec₂ (fun (c d : ℕ) => (c + 1) * (d + 1) + 1) :=
      Primrec.succ.comp₂ hmul
    have hcomp : Computable₂ (fun (c d : ℕ) => (c + 1) * (d + 1) + 1) :=
      hfn.to_comp
    refine ⟨_, hcomp.partrec₂, fun c d a b ha hb => ?_⟩
    simp only [E2val, Option.some.injEq] at ha hb
    set e : ℕ := (c + 1) * (d + 1) + 1 with he
    refine ⟨e, Part.mem_some _, ?_⟩
    simp only [E2val]
    have ha' : (a : ZMod 2) = (((c + 1 : ℕ)) : ZMod 2) :=
      congrArg Subtype.val ha.symm
    have hb' : (b : ZMod 2) = (((d + 1 : ℕ)) : ZMod 2) :=
      congrArg Subtype.val hb.symm
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hcast : ((((e + 1 : ℕ))) : ZMod 2) = (a : ZMod 2) * (b : ZMod 2) := by
      simp [he, Nat.cast_add, Nat.cast_mul, ha', hb']
      linear_combination h2
    have hsub :
        (⟨((((e + 1 : ℕ))) : ZMod 2), Subring.mem_top _⟩ :
          ↥(⊤ : Subring (ZMod 2))) = a * b := by
      apply Subtype.ext
      simp [hcast, Subring.coe_mul]
    exact congrArg some hsub

private theorem h12 : E1.ConvertsTo E2 := by
  refine ⟨_, Computable.succ.partrec, fun c a ha => ?_⟩
  simp only [E1, E1val, Option.some.injEq] at ha
  refine ⟨c + 1, Part.mem_some _, ?_⟩
  simp only [E2, E2val]
  have ha' : (a : ZMod 2) = (c : ZMod 2) :=
    congrArg Subtype.val ha.symm
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hcast : ((((c + 1 + 1 : ℕ))) : ZMod 2) = (a : ZMod 2) := by
    simp [Nat.cast_add, ha']
    linear_combination h2
  have hsub :
      (⟨((((c + 1 + 1 : ℕ))) : ZMod 2), Subring.mem_top _⟩ :
        ↥(⊤ : Subring (ZMod 2))) = a := by
    apply Subtype.ext
    simp [hcast]
  exact congrArg some hsub

private theorem h21 : E2.ConvertsTo E1 := by
  refine ⟨_, Computable.succ.partrec, fun c a ha => ?_⟩
  simp only [E2, E2val, Option.some.injEq] at ha
  refine ⟨c + 1, Part.mem_some _, ?_⟩
  simp only [E1, E1val]
  have ha' : (a : ZMod 2) = (((c + 1 : ℕ)) : ZMod 2) :=
    congrArg Subtype.val ha.symm
  have hcast : ((((c + 1 : ℕ))) : ZMod 2) = (a : ZMod 2) := ha'.symm
  have hsub :
      (⟨((((c + 1 : ℕ))) : ZMod 2), Subring.mem_top _⟩ :
        ↥(⊤ : Subring (ZMod 2))) = a := by
    apply Subtype.ext
    simp [hcast]
  exact congrArg some hsub

private theorem hdiff : E1.val 0 ≠ E2.val 0 := by decide

private theorem hiff :
    HilbertTenthDecidable (⊤ : Subring (ZMod 2)) E1 ↔
      HilbertTenthDecidable (⊤ : Subring (ZMod 2)) E2 :=
  hilbertTenthDecidable_congr _ h12 h21

private theorem mp :
    HilbertTenthDecidable (⊤ : Subring (ZMod 2)) E1 →
      HilbertTenthDecidable (⊤ : Subring (ZMod 2)) E2 :=
  hiff.mp

private theorem mpr :
    HilbertTenthDecidable (⊤ : Subring (ZMod 2)) E2 →
      HilbertTenthDecidable (⊤ : Subring (ZMod 2)) E1 :=
  hiff.mpr

private theorem trans {R : Type*} [CommRing R] (A : Subring R)
    {E₁ E₂ E₃ : Coding A} (h₁₂ : E₁.ConvertsTo E₂)
    (h₂₁ : E₂.ConvertsTo E₁) (h₂₃ : E₂.ConvertsTo E₃)
    (h₃₂ : E₃.ConvertsTo E₂) :
    HilbertTenthDecidable A E₁ ↔ HilbertTenthDecidable A E₃ :=
  (hilbertTenthDecidable_congr A h₁₂ h₂₁).trans
    (hilbertTenthDecidable_congr A h₂₃ h₃₂)

end CSLibExtTest.TheoryOfComputation.HilbertTenthOverRingHilbertTenthDecidableCongr
