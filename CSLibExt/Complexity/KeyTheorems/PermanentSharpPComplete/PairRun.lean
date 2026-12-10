/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.PairMachine

/-!
# The pair stage of the grid-matrix emitter: runs of the reading loops
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.PairMachine

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program

variable {D : ℕ} (f : ℕ → ℕ → Cmp → Cmp → Cmp → Bool)

theorem upd_I (w : W) (l : List Bool) : update w.S .I l = {w with I := l}.S := by
  funext k; cases k <;> rfl
theorem upd_J (w : W) (l : List Bool) : update w.S .J l = {w with J := l}.S := by
  funext k; cases k <;> rfl
theorem upd_Jb (w : W) (l : List Bool) : update w.S .Jb l = {w with Jb := l}.S := by
  funext k; cases k <;> rfl
theorem upd_tmp (w : W) (l : List Bool) : update w.S .tmp l = {w with tmp := l}.S := by
  funext k; cases k <;> rfl
theorem upd_inp (w : W) (l : List Bool) : update w.S .inp l = {w with inp := l}.S := by
  funext k; cases k <;> rfl
theorem upd_n (w : W) (l : List Bool) : update w.S .n l = {w with n := l}.S := by
  funext k; cases k <;> rfl
theorem upd_buf (w : W) (l : List Bool) : update w.S .buf l = {w with buf := l}.S := by
  funext k; cases k <;> rfl
theorem upd_out (w : W) (l : List Bool) : update w.S .out l = {w with out := l}.S := by
  funext k; cases k <;> rfl
theorem upd_ta (w : W) (l : List Bool) : update w.S .ta l = {w with ta := l}.S := by
  funext k; cases k <;> rfl
theorem upd_tb (w : W) (l : List Bool) : update w.S .tb l = {w with tb := l}.S := by
  funext k; cases k <;> rfl
theorem upd_cn (w : W) (x : Co) (l : List Bool) :
    update w.S (.cn x) l = {w with cn := update w.cn x l}.S := by
  funext k; cases k <;> simp [W.S, update]
theorem upd_cm (w : W) (x : Co) (l : List Bool) :
    update w.S (.cm x) l = {w with cm := update w.cm x l}.S := by
  funext k; cases k <;> simp [W.S, update]


theorem satAdd_zero (i : Fin (D + 1)) : satAdd i 0 = i := by
  ext; simp [satAdd]; omega

theorem satAdd_sat (i : Fin (D + 1)) (n : ℕ) : satAdd (sat i) n = satAdd i (n + 1) := by
  ext; simp [satAdd, sat]; omega

/-! ### Reading a unary block -/

/-- Stacks after reading a block of `I` into counter `x`. -/
def ocW (w : W) (x : Co) (l : List Bool) : W :=
  {w with I := urest l, cn := update w.cn x (List.replicate (uval l) true ++ w.cn x)}

/-- Stacks after reading a block of `J` into counter `x`. -/
def wcW (w : W) (x : Co) (l : List Bool) : W :=
  { w with
    J := urest l
    Jb := (upre l).reverse ++ w.Jb
    cm := update w.cm x (List.replicate (uval l) true ++ w.cm x) }

theorem od_run : ∀ (l : List Bool) (i : Fin (D + 1)) (v : Bool) (w : W), w.I = l →
    Run (prog f) (uval l + 1) ⟨some (.od i), v, w.S⟩
      ⟨some (.oc (satAdd i (uval l)) .a), false, {w with I := urest l}.S⟩ := by
  intro l
  induction l with
  | nil =>
    intro i v w h
    exact Run.single (by simp [prog, rdL, TM2.stepAux, W.S, h, upd_I, uval, urest, satAdd_zero])
  | cons b l ih =>
    intro i v w h
    cases b with
    | false =>
      exact Run.single (by simp [prog, rdL, TM2.stepAux, W.S, h, upd_I, uval, urest, satAdd_zero])
    | true =>
      have h1 : Run (prog f) 1 ⟨some (.od i), v, w.S⟩ ⟨some (.od (sat i)), true,
          {w with I := l}.S⟩ := Run.single (by simp [prog, rdL, TM2.stepAux, W.S, h, upd_I])
      have h2 := ih (sat i) true {w with I := l} rfl
      rw [satAdd_sat] at h2
      exact (h1.trans h2).of_eq (by simp [uval]; omega)

theorem oc_run (d : Fin (D + 1)) (x : Co) : ∀ (l : List Bool) (v : Bool) (w : W), w.I = l →
    Run (prog f) (uval l + 1) ⟨some (.oc d x), v, w.S⟩
      ⟨some (nextO d x), false, (ocW w x l).S⟩ := by
  intro l
  induction l with
  | nil =>
    intro v w h
    refine Run.single ?_
    simp [prog, rdC, TM2.stepAux, W.S, h, upd_I, uval, urest, ocW]
  | cons b l ih =>
    intro v w h
    cases b with
    | false =>
      refine Run.single ?_
      simp [prog, rdC, TM2.stepAux, W.S, h, upd_I, uval, urest, ocW]
    | true =>
      have h1 : Run (prog f) 1 ⟨some (.oc d x), v, w.S⟩ ⟨some (.oc d x), true,
          {w with I := l, cn := update w.cn x (true :: w.cn x)}.S⟩ :=
        Run.single (by simp [prog, rdC, TM2.stepAux, W.S, h, upd_I, upd_cn])
      have h2 := ih true {w with I := l, cn := update w.cn x (true :: w.cn x)} rfl
      have r := h1.trans h2
      rw [show 1 + (uval l + 1) = uval (true :: l) + 1 by simp [uval]; omega] at r
      simpa [ocW, uval, urest, List.replicate_succ', update_idem] using r

theorem wd_run (d : Fin (D + 1)) : ∀ (l : List Bool) (i : Fin (D + 1)) (v : Bool) (w : W),
    w.J = l → Run (prog f) (uval l + 1) ⟨some (.wd d i), v, w.S⟩
      ⟨some (.wc d (satAdd i (uval l)) .a .eq .eq), false,
        {w with J := urest l, Jb := (upre l).reverse ++ w.Jb}.S⟩ := by
  intro l
  induction l with
  | nil =>
    intro i v w h
    refine Run.single ?_
    simp [prog, rdJL, TM2.stepAux, W.S, h, uval, urest, upre, satAdd_zero]
    cases w; simp_all
  | cons b l ih =>
    intro i v w h
    cases b with
    | false =>
      refine Run.single ?_
      simp [prog, rdJL, TM2.stepAux, W.S, h, upd_J, upd_Jb, uval, urest, upre, satAdd_zero]
    | true =>
      have h1 : Run (prog f) 1 ⟨some (.wd d i), v, w.S⟩ ⟨some (.wd d (sat i)), true,
          {w with J := l, Jb := true :: w.Jb}.S⟩ :=
        Run.single (by simp [prog, rdJL, TM2.stepAux, W.S, h, upd_J, upd_Jb])
      have h2 := ih (sat i) true {w with J := l, Jb := true :: w.Jb} rfl
      rw [satAdd_sat] at h2
      have r := h1.trans h2
      rw [show 1 + (uval l + 1) = uval (true :: l) + 1 by simp [uval]; omega] at r
      simpa [uval, urest, upre] using r

theorem wc_run (d e : Fin (D + 1)) (x : Co) (p q : Cmp) : ∀ (l : List Bool) (v : Bool) (w : W),
    w.J = l → Run (prog f) (uval l + 1) ⟨some (.wc d e x p q), v, w.S⟩
      ⟨some (.cs d e x p q), false, (wcW w x l).S⟩ := by
  intro l
  induction l with
  | nil =>
    intro v w h
    refine Run.single ?_
    simp [prog, rdJC, TM2.stepAux, W.S, h, urest, upre, wcW, uval, update_eq_self]
    cases w; simp_all
  | cons b l ih =>
    intro v w h
    cases b with
    | false =>
      refine Run.single ?_
      simp [prog, rdJC, TM2.stepAux, W.S, h, upd_J, upd_Jb, urest, upre, wcW, uval, update_eq_self]
    | true =>
      have h1 : Run (prog f) 1 ⟨some (.wc d e x p q), v, w.S⟩ ⟨some (.wc d e x p q), true,
          {w with J := l, Jb := true :: w.Jb, cm := update w.cm x (true :: w.cm x)}.S⟩ :=
        Run.single (by simp [prog, rdJC, TM2.stepAux, W.S, h, upd_J, upd_Jb, upd_cm])
      have h2 := ih true {w with J := l, Jb := true :: w.Jb, cm := update w.cm x (true :: w.cm x)}
        rfl
      have r := h1.trans h2
      rw [show 1 + (uval l + 1) = uval (true :: l) + 1 by simp [uval]; omega] at r
      simpa [wcW, uval, urest, upre, List.replicate_succ', update_idem] using r


/-! ### Comparing coordinates -/

theorem fin_run (d e : Fin (D + 1)) (x : Co) (p q r : Cmp) (m : ℕ) (v : Bool) (w : W)
    (hm : w.cm x = List.replicate m true) :
    Run (prog f) (m + 1) ⟨some (.fin d e x p q r), v, w.S⟩
      ⟨some (nextC d e p q r x), false, {w with cm := update w.cm x []}.S⟩ := by
  have h := xfer_run (M := prog f) (self := .fin d e x p q r) (next := nextC d e p q r x)
    (k := .cm x) (ps := []) rfl (by simp) (by simp) true m v w.S (by simpa [W.S] using hm)
  have ha : ∀ T : ∀ _ : K, List Bool, addU ([] : List (Σ _ : K, Bool)) m T = T := by
    intro T; funext k; simp [addU]
  rw [upd_cm, ha] at h
  exact h

theorem cmp_first (d e : Fin (D + 1)) (x : Co) (p q : Cmp) (a a' : ℕ) (v : Bool) (w : W)
    (hm : w.cm x = List.replicate a' true) (hn : w.cn x = List.replicate a true)
    (hta : w.ta = []) (htb : w.tb = []) :
    Run (prog f) (3 * min a' a + 3 + (if a' = a then 0 else 1)) ⟨some (.cs d e x p q), v, w.S⟩
      ⟨some (.dc d e x p q (compare a' a)), false, w.S⟩ :=
  cmp_run (M := prog f) (a := .cm x) (b := .cn x) (ta := .ta) (tb := .tb) (ua := true)
    (ub := true) (uta := true) (utb := true) (self := .cs d e x p q)
    (r := fun o => .cA d e x p q o) (rB := fun o => .cB d e x p q o)
    (out := fun o => .dc d e x p q o) rfl (fun _ => rfl) (fun _ => rfl) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) a' a v w.S (by simpa [W.S] using hm)
    (by simpa [W.S] using hn) (by simpa [W.S] using hta) (by simpa [W.S] using htb)

theorem cmp_second (d e : Fin (D + 1)) (x : Co) (p q : Cmp) (a a' : ℕ) (v : Bool) (w : W)
    (hm : w.cm x = List.replicate a' true) (hn : w.cn x = List.replicate a true)
    (hta : w.ta = []) (htb : w.tb = []) :
    Run (prog f) (3 * min a' a + 3 + (if a' = a then 0 else 1)) ⟨some (.cs2 d e x p q), v, w.S⟩
      ⟨some (.dc2 d e x p q (compare a' a)), false, w.S⟩ :=
  cmp_run (M := prog f) (a := .cm x) (b := .cn x) (ta := .ta) (tb := .tb) (ua := true)
    (ub := true) (uta := true) (utb := true) (self := .cs2 d e x p q)
    (r := fun o => .cA2 d e x p q o) (rB := fun o => .cB2 d e x p q o)
    (out := fun o => .dc2 d e x p q o) rfl (fun _ => rfl) (fun _ => rfl) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) a' a v w.S (by simpa [W.S] using hm)
    (by simpa [W.S] using hn) (by simpa [W.S] using hta) (by simpa [W.S] using htb)

theorem cs_run (d e : Fin (D + 1)) (x : Co) (p q : Cmp) (a a' : ℕ) (v : Bool) (w : W)
    (hm : w.cm x = List.replicate a' true) (hn : w.cn x = List.replicate a true)
    (hta : w.ta = []) (htb : w.tb = []) :
    RunLe (prog f) (8 * (a + a') + 20) ⟨some (.cs d e x p q), v, w.S⟩
      ⟨some (nextC d e p q (cmpCoord a a') x), false, {w with cm := update w.cm x []}.S⟩ := by
  have r1 := cmp_first f d e x p q a a' v w hm hn hta htb
  rcases Nat.lt_trichotomy a' a with hlt | heq | hgt
  · have hc : compare a' a = .lt := compare_lt_iff_lt.2 hlt
    have hk : cmpCoord a a' = .lt := by simp [cmpCoord, hlt]
    rw [hc] at r1
    have r2 : Run (prog f) 1 ⟨some (.dc d e x p q .lt), false, w.S⟩
        ⟨some (.fin d e x p q .lt), false, w.S⟩ := Run.single (by simp [prog, TM2.stepAux])
    have r3 := fin_run f d e x p q .lt a' false w hm
    rw [hk]
    exact ((r1.trans r2).trans r3).le (by split <;> omega)
  · subst heq
    have hk : cmpCoord a' a' = .eq := by simp [cmpCoord]
    rw [show compare a' a' = .eq from compare_eq_iff_eq.2 rfl] at r1
    have r2 : Run (prog f) 1 ⟨some (.dc d e x p q .eq), false, w.S⟩
        ⟨some (.fin d e x p q .eq), false, w.S⟩ := Run.single (by simp [prog, TM2.stepAux])
    have r3 := fin_run f d e x p q .eq a' false w hm
    rw [hk]
    exact ((r1.trans r2).trans r3).le (by simp; omega)
  · have hc : compare a' a = .gt := compare_gt_iff_gt.2 hgt
    rw [hc] at r1
    obtain ⟨b, rfl⟩ : ∃ b, a' = b + 1 := ⟨a' - 1, by omega⟩
    let w₁ : W := {w with cm := update w.cm x (List.replicate b true)}
    have r2 : Run (prog f) 1 ⟨some (.dc d e x p q .gt), false, w.S⟩
        ⟨some (.cs2 d e x p q), false, w₁.S⟩ :=
      Run.single (by simp [prog, TM2.stepAux, W.S, hm, upd_cm, w₁, List.replicate_succ])
    have r3 := cmp_second f d e x p q a b false w₁ (by simp [w₁]) (by simpa [w₁] using hn)
      (by simpa [w₁] using hta) (by simpa [w₁] using htb)
    have r4 : Run (prog f) 1 ⟨some (.dc2 d e x p q (compare b a)), false, w₁.S⟩
        ⟨some (.fin d e x p q (succCmp (compare b a))), false, w₁.S⟩ :=
      Run.single (by simp [prog, TM2.stepAux])
    have r5 := fin_run f d e x p q (succCmp (compare b a)) b false w₁ (by simp [w₁])
    have hk : cmpCoord a (b + 1) = succCmp (compare b a) := by
      rcases Nat.lt_trichotomy b a with h | h | h
      · omega
      · subst h
        simp only [cmpCoord, succCmp, compare_eq_iff_eq.2 rfl]
        split_ifs <;> first | rfl | omega
      · rw [compare_gt_iff_gt.2 h]; simp only [cmpCoord, succCmp]; split_ifs <;> first | rfl | omega
    have hw : ({w₁ with cm := update w₁.cm x []} : W) = {w with cm := update w.cm x []} := by
      simp [w₁, update_idem]
    rw [hk, ← hw]
    exact ((((r1.trans r2).trans r3).trans r4).trans r5).le (by split <;> split <;> omega)

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.PairMachine
