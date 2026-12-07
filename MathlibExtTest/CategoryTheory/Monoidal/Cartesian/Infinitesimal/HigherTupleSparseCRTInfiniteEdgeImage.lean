/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTEdgeImage
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTComponents

/-!
At modulus `4`, each of two infinite paths is connected. At modulus `8`, only even
vertices survive, and adding edges between corresponding even vertices joins the two
copies without connecting different indices. The new edges test more than the original
successor edges, whose gcd is only `4`.
-/

noncomputable section

open CategoryTheory Limits higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleSparseCRTInfiniteEdgeImageTests

open HigherTupleSparseCRTComponentsTests (castMap point point_cast rings casts two)
attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private abbrev I := ℕ × Bool
private def phase (n : ℕ) : Bool := decide (n % 2 = 0)
private def modulus (p : Bool) : ℕ := if p then 16 else 12
private def M (i : I) : ℕ := modulus (phase i.1)
private def edges (i j : I) : Prop := j.1 = i.1 + 1 ∧ i.2 = j.2
private def larger (i j : I) : Prop := edges i j ∨ (i.1 = j.1 ∧ phase i.1 = true)
private theorem incl (i j : I) : edges i j → larger i j := Or.inl

private theorem next_phase (n : ℕ) : phase (n + 1) = !(phase n) := by
  unfold phase
  by_cases h : n % 2 = 0
  · have h' : (n + 1) % 2 ≠ 0 := by omega
    simp only [h, h', decide_true, decide_false, Bool.not_true]
  · have h' : (n + 1) % 2 = 0 := by omega
    simp only [h, h', decide_true, decide_false, Bool.not_false]

private theorem positiveModulus (i : I) : M i ≠ 0 :=
  (by decide : ∀ p : Bool, modulus p ≠ 0) _
private theorem four_dvd (i : I) : 4 ∣ M i := (by decide : ∀ p : Bool, 4 ∣ modulus p) _
private theorem eight_dvd_iff (i : I) : 8 ∣ M i ↔ phase i.1 = true :=
  (by decide : ∀ p : Bool, 8 ∣ modulus p ↔ p = true) _

private abbrev cls (E : I → I → Prop) (q : ℕ) (i : I) (h : q ∣ M i) :
    CRTSupportComponents M E q := Quot.mk _ ⟨i, h⟩

/-- At exponent two a path reaches every index, on either copy. -/
private theorem path4 (b : Bool) (n : ℕ) :
    cls edges 4 (0, b) (four_dvd _) = cls edges 4 (n, b) (four_dvd _) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (Quot.sound (show edges (n, b) (n + 1, b) from ⟨rfl, rfl⟩))

example (b : Bool) (n m : ℕ) :
    cls edges 4 (n, b) (four_dvd _) = cls edges 4 (m, b) (four_dvd _) :=
  (path4 b n).symm.trans (path4 b m)

private def index8 : CRTSupportComponents M larger 8 → ℕ :=
  Quot.lift (fun a : {i : I // 8 ∣ M i} ↦ a.val.1) fun a b e ↦ by
    rcases e with ⟨h, -⟩ | ⟨h, -⟩
    · have h₀ := (eight_dvd_iff a.val).mp a.property
      have h₁ := (eight_dvd_iff b.val).mp b.property
      rw [h, next_phase, h₀] at h₁
      contradiction
    · exact h

/-- At exponent three, even after adding the new edges, distinct indices cannot be joined. -/
example {a b : I} (ha : 8 ∣ M a) (hb : 8 ∣ M b) (h : a.1 ≠ b.1) :
    cls larger 8 a ha ≠ cls larger 8 b hb := fun e ↦ h (congrArg index8 e)

example (n : ℕ) (h : phase n = true) :
    cls larger 8 (n, false) ((eight_dvd_iff _).mpr h) =
      cls larger 8 (n, true) ((eight_dvd_iff _).mpr h) :=
  Quot.sound (Or.inr ⟨rfl, h⟩ : larger (n, false) (n, true))

private abbrev D (m : ℕ) := higherInfinitesimalsTuple (ZMod m) 3 2
private def coords (p flip : Bool) : Fin 2 → ℕ := if p && flip then ![2, 6] else ![6, 6]
private def seed (bad : Bool) (i : I) : Fin 2 → ℕ :=
  coords (phase i.1) (decide (i.1 = 0) != (bad && i.2))
private theorem words (bad : Bool) (i : I) (w : Fin 4 → Fin 2) : M i ∣ ∏ j, seed bad i (w j) :=
  (by decide : ∀ p flip (w : Fin 4 → Fin 2), modulus p ∣ ∏ j, coords p flip (w j)) _ _ w

private abbrev vertex (bad : Bool) (i : I) : PUnit ⟶ D (M i) := point (seed bad i) (words bad i)
private abbrev g (i j : I) := Nat.gcd (M i) (M j)

private theorem selected_gcd {i j : I} (e : edges i j) : g i j = 4 := by
  have hh : phase j.1 = !(phase i.1) := e.1 ▸ next_phase i.1
  change Nat.gcd (modulus (phase i.1)) (modulus (phase j.1)) = 4
  rw [hh]
  exact (by decide : ∀ p : Bool, Nat.gcd (modulus p) (modulus (!p)) = 4) _

private theorem selected_casts (bad : Bool) (i j : I) (e : edges i j) :
    vertex bad i ≫ castMap (Nat.gcd_dvd_left (M i) (M j)) =
      vertex bad j ≫ castMap (Nat.gcd_dvd_right (M i) (M j)) := by
  rw [point_cast, point_cast]
  apply hom_ext (ZMod (g i j)) 3 2
  intro c
  simp only [lift_coord]
  apply ConcreteCategory.ext_apply
  intro t
  change (seed bad i c : ZMod (g i j)) = (seed bad j c : ZMod (g i j))
  rw [selected_gcd e]
  exact (by decide : ∀ p q x y c, (coords p x c : ZMod 4) = (coords q y c : ZMod 4)) _ _ _ _ c

private def family (bad : Bool) : FiniteCRTSparseTupleFamily M edges 3 2 PUnit :=
  ⟨vertex bad, fun i j e ↦ selected_casts bad i j e⟩

private def surviving : FiniteCRTSparseTupleFamily M larger 3 2 PUnit :=
  ⟨vertex false, fun i j e ↦ by
    change vertex false i ≫ castMap (Nat.gcd_dvd_left (M i) (M j)) =
      vertex false j ≫ castMap (Nat.gcd_dvd_right (M i) (M j))
    rcases e with e | ⟨e, -⟩
    · exact selected_casts false i j e
    · rw [point_cast, point_cast]
      apply hom_ext (ZMod (g i j)) 3 2
      intro c
      simp only [lift_coord]
      apply ConcreteCategory.ext_apply
      intro t
      change (seed false i c : ZMod (g i j)) = (seed false j c : ZMod (g i j))
      simp only [seed, e, Bool.false_and]⟩

private abbrev cmp (E : I → I → Prop) :=
  crtSparseTupleComponentsEquiv M E rings casts 3 2 PUnit positiveModulus
private abbrev forget (x : FiniteCRTSparseTupleFamily M larger 3 2 PUnit) :
    FiniteCRTSparseTupleFamily M edges 3 2 PUnit := ⟨x.val, fun i j e ↦ x.property i j (incl i j e)⟩
private abbrev image (x : CRTSupportTupleData M edges rings casts 3 2 PUnit) : Prop :=
  ∃ s : FiniteCRTSparseTupleFamily M larger 3 2 PUnit, cmp edges (forget s) = x

private theorem survives : image (cmp edges (family false)) := ⟨surviving, rfl⟩

private theorem readCast {m : ℕ} (bad : Bool) (i : I) (h : m ∣ M i) (c : Fin 2) :
    ((vertex bad i ≫ castMap h) ≫ coord (ZMod m) 3 2 c) PUnit.unit = (seed bad i c : ZMod m) := by
  rw [point_cast, lift_coord]
  rfl

/-- Every original successor edge reads the same nonzero residue at both ends. -/
example (bad b : Bool) (n : ℕ) :
    let i : I := (n, b)
    let j : I := (n + 1, b)
    ((vertex bad i ≫ castMap (Nat.gcd_dvd_left (M i) (M j))) ≫
      coord (ZMod (g i j)) 3 2 0) PUnit.unit = 2 ∧
    ((vertex bad j ≫ castMap (Nat.gcd_dvd_right (M i) (M j))) ≫
      coord (ZMod (g i j)) 3 2 0) PUnit.unit = 2 := by
  dsimp only
  rw [readCast, readCast]
  have hg : g (n, b) (n + 1, b) = 4 :=
    selected_gcd (show edges (n, b) (n + 1, b) from ⟨rfl, rfl⟩)
  have residue {m : ℕ} (eq : m = 4) (p flip : Bool) :
      (coords p flip 0 : ZMod m) = 2 := by
    subst m
    exact (by decide : ∀ a b, (coords a b 0 : ZMod 4) = 2) p flip
  exact ⟨residue hg _ _, residue hg _ _⟩

private abbrev at8 (E : I → I → Prop) (i : I) (h : 8 ∣ M i) := cls E 8 i h
private theorem componentRead (bad : Bool) (i : I) (h : 8 ∣ M i) :
    ((cmp edges (family bad)).value two 3 (at8 edges i h) ≫
      coord (ZMod 8) 3 2 0) PUnit.unit = (seed bad i 0 : ZMod 8) :=
  readCast bad i h 0

/-- The surviving choices at two distinct even indices need not agree at exponent three. -/
example : ((cmp edges (family false)).value two 3 (at8 edges (0, false) (by decide)) ≫
      coord (ZMod 8) 3 2 0) PUnit.unit = 2 ∧
    ((cmp edges (family false)).value two 3 (at8 edges (2, true) (by decide)) ≫
      coord (ZMod 8) 3 2 0) PUnit.unit = 6 :=
  ⟨(componentRead false (0, false) (by decide)).trans (by decide),
    (componentRead false (2, true) (by decide)).trans (by decide)⟩

/-- At every even vertex, the native upper choice reduces to the lower component's value. -/
example (bad : Bool) (i : I) (hi : 8 ∣ M i) :
    (((cmp edges (family bad)).value two 3 (at8 edges i hi) ≫
      castMap (by decide : 4 ∣ 8)) ≫ coord (ZMod 4) 3 2 0) PUnit.unit = 2 := by
  have step : (cmp edges (family bad)).value two 3 (at8 edges i hi) ≫
      castMap (by decide : 4 ∣ 8) =
      (cmp edges (family bad)).value two 2 (cls edges 4 i (four_dvd i)) :=
    (cmp edges (family bad)).reduce two 2 3 (by decide) i hi
  rw [step]
  change ((vertex bad i ≫ castMap (four_dvd i)) ≫ coord (ZMod 4) 3 2 0) PUnit.unit = 2
  rw [readCast]
  exact (by decide : ∀ p flip, (coords p flip 0 : ZMod 4) = 2) _ _

private abbrev a : I := (0, false)
private abbrev b : I := (0, true)
private theorem newEdge : larger a b := Or.inr ⟨rfl, rfl⟩

example : ((vertex true a ≫ castMap (Nat.gcd_dvd_left (M a) (M b))) ≫
      coord (ZMod (g a b)) 3 2 0) PUnit.unit = 2 ∧
    ((vertex true b ≫ castMap (Nat.gcd_dvd_right (M a) (M b))) ≫
      coord (ZMod (g a b)) 3 2 0) PUnit.unit = 6 :=
  ⟨(readCast true a (Nat.gcd_dvd_left (M a) (M b)) 0).trans (by decide),
    (readCast true b (Nat.gcd_dvd_right (M a) (M b)) 0).trans (by decide)⟩

/-- The obstruction is already detected at the new edge's actual gcd, which is `16`. -/
example : ¬ image (cmp edges (family true)) := by
  rintro ⟨x, hx⟩
  have h := congrArg (cmp edges).symm hx
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  have hv := congrArg Subtype.val h
  change x.val = (family true).val at hv
  have e := x.property a b newEdge
  change x.val a ≫ castMap (Nat.gcd_dvd_left (M a) (M b)) =
    x.val b ≫ castMap (Nat.gcd_dvd_right (M a) (M b)) at e
  rw [hv] at e
  have hread := congrArg (fun z : PUnit ⟶ D (g a b) ↦
    (z ≫ coord (ZMod (g a b)) 3 2 0) PUnit.unit) e
  change ((vertex true a ≫ castMap _) ≫ coord (ZMod (g a b)) 3 2 0) PUnit.unit =
    ((vertex true b ≫ castMap _) ≫ coord (ZMod (g a b)) 3 2 0) PUnit.unit at hread
  rw [readCast, readCast] at hread
  exact (by decide : (seed true a 0 : ZMod (g a b)) ≠ (seed true b 0 : ZMod (g a b))) hread

private abbrev qmap (q : ℕ) : CRTSupportComponents M edges q → CRTSupportComponents M larger q :=
  Quot.lift (fun i : {i : I // q ∣ M i} ↦ Quot.mk _ i)
    (fun i j (e : edges i.val j.val) ↦ Quot.sound (incl i.val j.val e))

example (p : {p : ℕ // p.Prime}) (e : ℕ)
    (u v : CRTSupportComponents M edges (p.val ^ e))
    (h : qmap (p.val ^ e) u = qmap (p.val ^ e) v) :
    (cmp edges (family false)).value p e u = (cmp edges (family false)).value p e v :=
  (crtSparseTupleComponents_forgetEdges_image_iff M incl rings casts 3 2 PUnit positiveModulus
    (cmp edges (family false))).mp survives p e u v h

end HigherTupleSparseCRTInfiniteEdgeImageTests
