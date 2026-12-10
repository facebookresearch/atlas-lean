/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.PairWalk

/-!
# The pair stage of the grid-matrix emitter: the outer walk
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.PairMachine

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program

variable {D : ℕ} (f : ℕ → ℕ → Cmp → Cmp → Cmp → Bool)

theorem length_parseItems_le : ∀ (l : List Bool), (parseItems D l).length ≤ l.length := by
  suffices H : ∀ n (l : List Bool), l.length = n → (parseItems D l).length ≤ l.length from
    fun l => H _ l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn
    by_cases hl : l = []
    · subst hl; simp
    · rw [parseItems_cons hl, List.length_cons]
      have h := length_irest_lt hl
      have := ih _ (hn ▸ h) (irest l) rfl
      omega

theorem drain_run (l nx : Lab D) (k : K) (hp : prog f l = xfer k [] l nx) (m : ℕ) (v : Bool)
    (S : ∀ _ : K, List Bool) (hk : S k = List.replicate m true) :
    Run (prog f) (m + 1) ⟨some l, v, S⟩ ⟨some nx, false, update S k []⟩ := by
  have h := xfer_run (M := prog f) (self := l) (next := nx) (k := k) (ps := []) hp (by simp)
    (by simp) true m v S hk
  have ha : ∀ T : ∀ _ : K, List Bool, addU ([] : List (Σ _ : K, Bool)) m T = T := by
    intro T; funext k; simp [addU]
  rw [ha] at h
  exact h

theorem moveAll_run (l nx : Lab D) (a b : K) (hp : prog f l = moveB a b some id l nx) (hab : a ≠ b)
    (p : List Bool) (v : Bool) (S : ∀ _ : K, List Bool) (ha : S a = p) :
    ∃ v', Run (prog f) (p.length + 1) ⟨some l, v, S⟩
      ⟨some nx, v', update (update S a []) b (p.reverse ++ S b)⟩ := by
  obtain ⟨v', S', r, h1, h2, h3⟩ := moveB_run (M := prog f) hp hab p p [] v S (by simp [ha])
    (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  have hS : S' = update (update S a []) b (p.reverse ++ S b) := by
    funext k
    by_cases hkb : k = b
    · subst hkb; simpa [List.map_id] using h2
    by_cases hka : k = a
    · subst hka; simp [update_of_ne hkb, h1]
    · simp [update_of_ne hkb, update_of_ne hka, h3 k hka hkb]
  exact ⟨v', hS ▸ r⟩

/-! ### Restoring the inner items -/

theorem rest_run (A₁ A₂ A₃ : ℕ) (l : List Bool) (v : Bool) (w : W) (hJ : w.J = [])
    (hJb : w.Jb = l.reverse) (hcn : w.cn = coords A₁ A₂ A₃) :
    ∃ v', RunLe (prog (D := D) f) (l.length + A₁ + A₂ + A₃ + 4) ⟨some .rs, v, w.S⟩
      ⟨some .top, v', {w with J := l, Jb := [], cn := fun _ => []}.S⟩ := by
  obtain ⟨v₁, r1⟩ := moveAll_run (D := D) f .rs (.cl .a) .Jb .J rfl (by simp) l.reverse v w.S
    (by simp [W.S, hJb])
  have e1 : update (update w.S .Jb []) .J (l.reverse.reverse ++ w.S .J) =
      ({w with J := l, Jb := []} : W).S := by
    rw [upd_Jb, upd_J]; simp [W.S, hJ]
  rw [e1] at r1
  have r2 := drain_run (D := D) f (.cl .a) (.cl .b) (.cn .a) rfl A₁ v₁
    ({w with J := l, Jb := []} : W).S
    (by simp [W.S, hcn, coords])
  have r3 := drain_run (D := D) f (.cl .b) (.cl .c) (.cn .b) rfl A₂ false
    (update ({w with J := l, Jb := []} : W).S (.cn .a) []) (by simp [W.S, hcn, coords])
  have r4 := drain_run (D := D) f (.cl .c) .top (.cn .c) rfl A₃ false
    (update (update ({w with J := l, Jb := []} : W).S (.cn .a) []) (.cn .b) [])
    (by simp [W.S, hcn, coords])
  have e2 : update (update (update ({w with J := l, Jb := []} : W).S (.cn .a) []) (.cn .b) [])
      (.cn .c) [] = ({w with J := l, Jb := [], cn := fun _ => []} : W).S := by
    rw [upd_cn, upd_cn, upd_cn]
    congr 2
    funext x; cases x <;> simp [update]
  rw [e2] at r4
  refine ⟨false, ((((r1.trans r2).trans r3).trans r4).le ?_)⟩
  simp; omega


/-! ### One outer item -/

/-- The row of pair bits of an outer item against the inner items `ys`. -/
def row (x : ℕ × ℕ × ℕ × ℕ) (ys : List (ℕ × ℕ × ℕ × ℕ)) : List Bool :=
  ys.map fun y =>
    f x.1 y.1 (cmpCoord x.2.1 y.2.1) (cmpCoord x.2.2.1 y.2.2.1) (cmpCoord x.2.2.2 y.2.2.2)

/-- Stacks after one outer item. -/
def oitemW (w : W) (l J₀ : List Bool) : W :=
  { w with
    I := irest l
    n := true :: w.n
    buf := (row f (item1 D l) (parseItems D J₀)).reverse ++ w.buf }

theorem oitem_run (l J₀ : List Bool) (hl : l ≠ []) (v : Bool) (w : W) (hI : w.I = l)
    (hJ : w.J = J₀) (hJb : w.Jb = []) (hcn : w.cn = fun _ => []) (hcm : ∀ y, w.cm y = [])
    (hta : w.ta = []) (htb : w.tb = []) :
    ∃ v', RunLe (prog (D := D) f)
      (J₀.length * (40 * (l.length + J₀.length) + 101) + 2 * l.length + J₀.length + 20)
      ⟨some .top, v, w.S⟩ ⟨some .top, v', (oitemW (D := D) f w l J₀).S⟩ := by
  obtain ⟨b, l', rfl⟩ : ∃ b l', l = b :: l' := by
    cases l with | nil => exact absurd rfl hl | cons b l' => exact ⟨b, l', rfl⟩
  set l := b :: l' with hl_def
  have r0 : Run (prog (D := D) f) 1 ⟨some .top, v, w.S⟩ ⟨some (.od 0), true, w.S⟩ :=
    Run.single (by simp [prog, TM2.stepAux, W.S, hI, hl_def])
  have r1 := od_run (D := D) f l 0 true w hI
  set e := satAdd (0 : Fin (D + 1)) (uval l) with he
  set l₁ := urest l
  set l₂ := urest l₁
  set l₃ := urest l₂
  set w₁ : W := {w with I := l₁}
  have r2 := oc_run f e .a l₁ false w₁ rfl
  set w₂ := ocW w₁ .a l₁
  have r3 := oc_run f e .b l₂ false w₂ rfl
  set w₃ := ocW w₂ .b l₂
  have r4 := oc_run f e .c l₃ false w₃ rfl
  set w₄ := ocW w₃ .c l₃
  have r5 : Run (prog (D := D) f) 1 ⟨some (.inc e), false, w₄.S⟩
      ⟨some (.wtop e), false, {w₄ with n := true :: w₄.n}.S⟩ :=
    Run.single (by simp [prog, TM2.stepAux, upd_n]; rfl)
  set w₅ : W := {w₄ with n := true :: w₄.n}
  have hcn₅ : w₅.cn = coords (uval l₁) (uval l₂) (uval l₃) := by
    funext x; cases x <;> simp [w₅, w₄, w₃, w₂, w₁, ocW, hcn, coords, update]
  have r6 := walk_run f e (uval l₁) (uval l₂) (uval l₃) J₀ false w₅
    (by simp [w₅, w₄, w₃, w₂, w₁, ocW, hJ]) hcn₅ (by simpa [w₅, w₄, w₃, w₂, w₁, ocW] using hcm)
    (by simpa [w₅, w₄, w₃, w₂, w₁, ocW] using hta) (by simpa [w₅, w₄, w₃, w₂, w₁, ocW] using htb)
  obtain ⟨v₇, r7⟩ := rest_run (D := D) f (uval l₁) (uval l₂) (uval l₃) J₀ false
    (walkW f e (uval l₁) (uval l₂) (uval l₃) w₅ J₀) (by simp [walkW])
    (by simp [walkW, w₅, w₄, w₃, w₂, w₁, ocW, hJb]) (by simpa [walkW] using hcn₅)
  have hw : ({walkW f e (uval l₁) (uval l₂) (uval l₃) w₅ J₀ with
      J := J₀, Jb := [], cn := fun _ => []} : W) = oitemW (D := D) f w l J₀ := by
    have hev : e.val = min (uval l) D := by simp [he, satAdd]
    cases w
    simp_all [walkW, oitemW, w₅, w₄, w₃, w₂, w₁, ocW, row, pbit, item1, irest, l₁, l₂, l₃]
  rw [hw] at r7
  have hs := uval_sum_le l
  refine ⟨v₇, ((((((r0.le le_rfl).trans (r1.le le_rfl)).trans (r2.le le_rfl)).trans
    (r3.le le_rfl)).trans (r4.le le_rfl) |>.trans (r5.le le_rfl)).trans r6 |>.trans r7).mono ?_⟩
  have h2 : 40 * (uval l₁ + uval l₂ + uval l₃ + J₀.length) + 101 ≤
      40 * (l.length + J₀.length) + 101 := by simp only [l₁, l₂, l₃] at *; omega
  have h3 := Nat.mul_le_mul (Nat.le_refl J₀.length) h2
  simp only [l₁, l₂, l₃] at *
  omega

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.PairMachine
