/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.PairRun

/-!
# The pair stage of the grid-matrix emitter: the inner walk
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.PairMachine

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program

variable {D : ℕ} (f : ℕ → ℕ → Cmp → Cmp → Cmp → Bool)

/-- The bits of one item: the four consumed unary blocks. -/
def ipre (l : List Bool) : List Bool :=
  upre l ++ upre (urest l) ++ upre (urest (urest l)) ++ upre (urest (urest (urest l)))

theorem ipre_append_irest (l : List Bool) : ipre l ++ irest l = l := by
  simp only [ipre, irest, List.append_assoc, upre_append_urest]

/-- The outer coordinates as a function. -/
def coords (A₁ A₂ A₃ : ℕ) : Co → List Bool
  | .a => List.replicate A₁ true
  | .b => List.replicate A₂ true
  | .c => List.replicate A₃ true

/-- The bit of the pair of an outer item with descriptor `d` and coordinates `A` and an inner
item `y`. -/
def pbit (d : Fin (D + 1)) (A₁ A₂ A₃ : ℕ) (y : ℕ × ℕ × ℕ × ℕ) : Bool :=
  f d.val y.1 (cmpCoord A₁ y.2.1) (cmpCoord A₂ y.2.2.1) (cmpCoord A₃ y.2.2.2)

theorem wc_cs (d e : Fin (D + 1)) (x : Co) (p q : Cmp) (A : ℕ) (l : List Bool) (v : Bool)
    (w : W) (hJ : w.J = l) (hm : w.cm x = []) (hn : w.cn x = List.replicate A true)
    (hta : w.ta = []) (htb : w.tb = []) :
    RunLe (prog f) (9 * (A + uval l) + 21) ⟨some (.wc d e x p q), v, w.S⟩
      ⟨some (nextC d e p q (cmpCoord A (uval l)) x), false,
        {w with J := urest l, Jb := (upre l).reverse ++ w.Jb}.S⟩ := by
  have r1 := wc_run f d e x p q l v w hJ
  have r2 := cs_run f d e x p q A (uval l) false (wcW w x l) (by simp [wcW, hm])
    (by simpa [wcW] using hn) (by simpa [wcW] using hta) (by simpa [wcW] using htb)
  have hw : ({wcW w x l with cm := update (wcW w x l).cm x []} : W) =
      {w with J := urest l, Jb := (upre l).reverse ++ w.Jb} := by
    simp only [wcW, update_idem]
    congr 1
    rw [← hm, update_eq_self]
  rw [hw] at r2
  exact ((r1.le le_rfl).trans r2).mono (by omega)


/-- The first item of a nonempty bit list, as `parseItems` reads it. -/
def item1 (D : ℕ) (l : List Bool) : ℕ × ℕ × ℕ × ℕ :=
  (min (uval l) D, uval (urest l), uval (urest (urest l)), uval (urest (urest (urest l))))

theorem uval_sum_le (l : List Bool) :
    uval l + uval (urest l) + uval (urest (urest l)) + uval (urest (urest (urest l))) ≤
      l.length := by
  have h1 := uval_add_length_urest l
  have h2 := uval_add_length_urest (urest l)
  have h3 := uval_add_length_urest (urest (urest l))
  have h4 := uval_add_length_urest (urest (urest (urest l)))
  omega

/-- Stacks after the inner walk passed one item. -/
def itemW (d : Fin (D + 1)) (A₁ A₂ A₃ : ℕ) (w : W) (l : List Bool) : W :=
  { w with
    J := irest l
    Jb := (ipre l).reverse ++ w.Jb
    buf := pbit f d A₁ A₂ A₃ (item1 D l) :: w.buf }

theorem item_run (d : Fin (D + 1)) (A₁ A₂ A₃ : ℕ) (l : List Bool) (hl : l ≠ []) (v : Bool)
    (w : W) (hJ : w.J = l) (hcn : w.cn = coords A₁ A₂ A₃) (hcm : ∀ y, w.cm y = [])
    (hta : w.ta = []) (htb : w.tb = []) :
    RunLe (prog f) (40 * (A₁ + A₂ + A₃ + l.length) + 100) ⟨some (.wtop d), v, w.S⟩
      ⟨some (.wtop d), false, (itemW f d A₁ A₂ A₃ w l).S⟩ := by
  obtain ⟨b, l', rfl⟩ : ∃ b l', l = b :: l' := by
    cases l with | nil => exact absurd rfl hl | cons b l' => exact ⟨b, l', rfl⟩
  set l := b :: l' with hl_def
  have r0 : Run (prog f) 1 ⟨some (.wtop d), v, w.S⟩ ⟨some (.wd d 0), true, w.S⟩ :=
    Run.single (by simp [prog, TM2.stepAux, W.S, hJ, hl_def])
  have r1 := wd_run f d l 0 true w hJ
  set e := satAdd (0 : Fin (D + 1)) (uval l) with he
  set l₁ := urest l
  set l₂ := urest l₁
  set l₃ := urest l₂
  set w₁ : W := {w with J := l₁, Jb := (upre l).reverse ++ w.Jb}
  have r2 := wc_cs f d e .a .eq .eq A₁ l₁ false w₁ rfl (hcm _) (by simp [w₁, hcn, coords])
    hta htb
  set w₂ : W := {w₁ with J := l₂, Jb := (upre l₁).reverse ++ w₁.Jb}
  have r3 := wc_cs f d e .b (cmpCoord A₁ (uval l₁)) .eq A₂ l₂ false w₂ rfl (hcm _)
    (by simp [w₂, w₁, hcn, coords]) hta htb
  set w₃ : W := {w₂ with J := l₃, Jb := (upre l₂).reverse ++ w₂.Jb}
  have r4 := wc_cs f d e .c (cmpCoord A₁ (uval l₁)) (cmpCoord A₂ (uval l₂)) A₃ l₃ false w₃ rfl
    (hcm _)
    (by simp [w₃, w₂, w₁, hcn, coords]) hta htb
  set w₄ : W := {w₃ with J := urest l₃, Jb := (upre l₃).reverse ++ w₃.Jb}
  have r5 : Run (prog f) 1
      ⟨some (.em d e (cmpCoord A₁ (uval l₁)) (cmpCoord A₂ (uval l₂)) (cmpCoord A₃ (uval l₃))),
        false, w₄.S⟩
      ⟨some (.wtop d), false, {w₄ with buf := pbit f d A₁ A₂ A₃ (item1 D l) :: w₄.buf}.S⟩ := by
    refine Run.single ?_
    have hev : e.val = min (uval l) D := by simp [he, satAdd]
    simp [prog, TM2.stepAux, upd_buf, pbit, item1, hev, l₁, l₂, l₃]; rfl
  have hw : ({w₄ with buf := pbit f d A₁ A₂ A₃ (item1 D l) :: w₄.buf} : W) =
      itemW f d A₁ A₂ A₃ w l := by
    simp [itemW, w₄, w₃, w₂, w₁, ipre, irest, l₁, l₂, l₃]
  rw [hw] at r5
  have hs := uval_sum_le l
  exact (((((r0.le le_rfl).trans (r1.le le_rfl)).trans r2).trans r3).trans r4 |>.trans
    (r5.le le_rfl)).mono (by simp only [l₁, l₂, l₃] at *; omega)


/-- Stacks after the whole inner walk. -/
def walkW (d : Fin (D + 1)) (A₁ A₂ A₃ : ℕ) (w : W) (l : List Bool) : W :=
  { w with
    J := []
    Jb := l.reverse ++ w.Jb
    buf := ((parseItems D l).map (pbit f d A₁ A₂ A₃)).reverse ++ w.buf }

theorem walk_run (d : Fin (D + 1)) (A₁ A₂ A₃ : ℕ) : ∀ (l : List Bool) (v : Bool) (w : W),
    w.J = l → w.cn = coords A₁ A₂ A₃ → (∀ y, w.cm y = []) → w.ta = [] → w.tb = [] →
    RunLe (prog f) (l.length * (40 * (A₁ + A₂ + A₃ + l.length) + 101) + 1)
      ⟨some (.wtop d), v, w.S⟩ ⟨some .rs, false, (walkW f d A₁ A₂ A₃ w l).S⟩ := by
  suffices H : ∀ n (l : List Bool), l.length = n → ∀ (v : Bool) (w : W),
      w.J = l → w.cn = coords A₁ A₂ A₃ → (∀ y, w.cm y = []) → w.ta = [] → w.tb = [] →
      RunLe (prog f) (l.length * (40 * (A₁ + A₂ + A₃ + l.length) + 101) + 1)
        ⟨some (.wtop d), v, w.S⟩ ⟨some .rs, false, (walkW f d A₁ A₂ A₃ w l).S⟩ from
    fun l => H _ l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro l hn v w hJ hcn hcm hta htb
    have ih : ∀ l' : List Bool, l'.length < l.length → ∀ (v : Bool) (w : W),
        w.J = l' → w.cn = coords A₁ A₂ A₃ → (∀ y, w.cm y = []) → w.ta = [] → w.tb = [] →
        RunLe (prog f) (l'.length * (40 * (A₁ + A₂ + A₃ + l'.length) + 101) + 1)
          ⟨some (.wtop d), v, w.S⟩ ⟨some .rs, false, (walkW f d A₁ A₂ A₃ w l').S⟩ :=
      fun l' hl' => ihn _ (hn ▸ hl') l' rfl
    by_cases hl : l = []
    · subst hl
      refine (Run.single ?_ : Run (prog f) 1 _ _).le (by simp)
      simp [prog, TM2.stepAux, W.S, hJ, walkW]
      cases w; simp_all
    · have r1 := item_run f d A₁ A₂ A₃ l hl v w hJ hcn hcm hta htb
      have hlt := length_irest_lt hl
      have r2 := ih (irest l) hlt false (itemW f d A₁ A₂ A₃ w l) rfl (by simpa [itemW] using hcn)
        (by simpa [itemW] using hcm) (by simpa [itemW] using hta) (by simpa [itemW] using htb)
      have hw : walkW f d A₁ A₂ A₃ (itemW f d A₁ A₂ A₃ w l) (irest l) = walkW f d A₁ A₂ A₃ w l := by
        simp only [walkW, itemW, parseItems_cons hl]
        congr 1
        · rw [← List.append_assoc, ← List.reverse_append, ipre_append_irest]
        · simp [item1]
      rw [hw] at r2
      refine (r1.trans r2).mono ?_
      have h1 : (irest l).length + 1 ≤ l.length := hlt
      have h2 : 40 * (A₁ + A₂ + A₃ + (irest l).length) + 101 ≤
          40 * (A₁ + A₂ + A₃ + l.length) + 101 := by
        omega
      have h3 := Nat.mul_le_mul (Nat.le_refl (irest l).length) h2
      have h4 : (irest l).length * (40 * (A₁ + A₂ + A₃ + l.length) + 101) +
          (40 * (A₁ + A₂ + A₃ + l.length) + 101) ≤
            l.length * (40 * (A₁ + A₂ + A₃ + l.length) + 101) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
      omega

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.PairMachine
