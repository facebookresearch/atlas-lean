/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.DenseSAT
public import MathlibExt.Computability.TuringMachine.Program

/-!
Count completed clauses and extract a literal column from dense CNF bits.
-/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal

open Turing MetaMathlibExt.TM2Program
open Cslib.Complexity.DenseSAT

namespace DenseClauseCount

inductive K | input | clauses deriving DecidableEq
inductive Lab | first | second (b : Bool) | done deriving DecidableEq

abbrev Γ (_ : K) := Bool

def tapes (bits : List Bool) (count : ℕ) : ∀ k : K, List (Γ k)
  | .input => bits
  | .clauses => cnt true count

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .first => .peek .input (fun _ b => b.isSome) <| .branch id
      (.pop .input (fun _ b => b.getD false) <| .goto Lab.second)
      (.goto fun _ => .done)
  | .second a => .peek .input (fun _ b => b.isSome) <| .branch id
      (.pop .input (fun _ b => b.getD false) <| .branch (fun b => !a && !b)
        (.push .clauses (fun _ => true) <| .goto fun _ => .first) (.goto fun _ => .first))
      (.goto fun _ => .done)
  | .done => .halt

private theorem update_input (x y : List Bool) (k : ℕ) :
    Function.update (tapes x k) .input y = tapes y k := by
  funext i; cases i <;> rfl

private theorem update_clauses (x : List Bool) (k : ℕ) :
    Function.update (tapes x k) .clauses (true :: cnt true k) = tapes x (k + 1) := by
  funext i; cases i <;> rfl

private theorem firstCons (a v : Bool) (r : List Bool) (count : ℕ) :
    Run prog 1 ⟨some .first, v, tapes (a :: r) count⟩
      ⟨some (.second a), a, tapes r count⟩ := by
  apply Run.single
  change (⟨some (.second a), a, Function.update (tapes (a :: r) count) .input r⟩ :
    TM2.Cfg Γ Lab Bool) = _
  rw [update_input]

private theorem secondCons (a b : Bool) (r : List Bool) (count : ℕ) :
    Run prog 1 ⟨some (.second a), a, tapes (b :: r) count⟩
      ⟨some .first, b, tapes r (if !a && !b then count + 1 else count)⟩ := by
  apply Run.single
  cases a <;> cases b
  · change (⟨some .first, false, Function.update (Function.update (tapes (false :: r) count)
      .input r) .clauses (true :: cnt true count)⟩ : TM2.Cfg Γ Lab Bool) = _
    rw [update_input, update_clauses]
    rfl
  · change (⟨some .first, true, Function.update (tapes (true :: r) count) .input r⟩ :
      TM2.Cfg Γ Lab Bool) = _
    rw [update_input]
    rfl
  · change (⟨some .first, false, Function.update (tapes (false :: r) count) .input r⟩ :
      TM2.Cfg Γ Lab Bool) = _
    rw [update_input]
    rfl
  · change (⟨some .first, true, Function.update (tapes (true :: r) count) .input r⟩ :
      TM2.Cfg Γ Lab Bool) = _
    rw [update_input]
    rfl

/- Only a complete clause terminator increments the counter, even on a partial last row. -/
theorem run (w : List Bool) (cur : Clause) (v : Bool) (count : ℕ) :
    Run prog (w.length + 1) ⟨some .first, v, tapes w count⟩
      ⟨some .done, false, tapes [] (count + (decodeAux w cur).length)⟩ := by
  induction w, cur using decodeAux.induct generalizing v count with
  | case1 r cur ih =>
    have h := (firstCons false v (false :: r) count).trans <|
      (secondCons false false r count).trans (ih false (count + 1))
    simpa [decodeAux, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  | case2 r cur ih =>
    have h := (firstCons false v (true :: r) count).trans <|
      (secondCons false true r count).trans (ih true count)
    simpa [decodeAux, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  | case3 s r cur ih =>
    have h := (firstCons true v (s :: r) count).trans <|
      (secondCons true s r count).trans (ih s count)
    simpa [decodeAux, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  | case4 w cur h1 h2 h3 =>
    rcases w with _ | ⟨a, _ | ⟨b, r⟩⟩
    · have h : Run prog 1 ⟨some .first, v, tapes [] count⟩
          ⟨some .done, false, tapes [] count⟩ := Run.single rfl
      simpa only [List.length_nil, zero_add, decodeAux, Nat.add_zero] using h
    · have h : Run prog 1 ⟨some (.second a), a, tapes [] count⟩
          ⟨some .done, false, tapes [] count⟩ := Run.single rfl
      simpa only [List.length_singleton, decodeAux, List.length_nil, Nat.add_zero] using
        (firstCons a v [] count).trans h
    · cases a <;> cases b <;> simp_all

end DenseClauseCount

/- A raw dense-CNF scan for one slot and one polarity. Only closed rows emit a bit. -/

open Cslib.Complexity DenseSAT

namespace DenseLiteralColumn

def slotMatches (i : ℕ) (b : Bool) (c : Clause) : Bool := c[i]? == some (some b)

def column (b : Bool) (reset : ℕ) : List Bool → ℕ → Bool → List Bool
  | false :: false :: w, _, hit => hit :: column b reset w reset false
  | false :: true :: w, left, hit => column b reset w (left - 1) hit
  | true :: s :: w, left, hit =>
    column b reset w (left - 1) (hit || (left == 1 && b == !s))
  | _, _, _ => []

private theorem slotMatches_snoc (i : ℕ) (b : Bool) (c : Clause) (s : Option Bool) :
    slotMatches i b (c ++ [s]) =
      (slotMatches i b c || (decide (i + 1 - c.length = 1) && (s == some b))) := by
  unfold slotMatches
  rw [List.getElem?_append]
  split_ifs with h
  · have h₀ : i + 1 - c.length ≠ 1 := by omega
    simp [h₀]
  · have hnone : c[i]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt h)
    rw [hnone]
    by_cases he : i = c.length
    · subst i
      simp
    · have hgt : 0 < i - c.length := by omega
      have h₁ : i + 1 - c.length ≠ 1 := by omega
      have hnone' : [s][i - c.length]? = none :=
        List.getElem?_eq_none_iff.mpr (by simp; omega)
      simp [hnone', h₁]

/- The scan returns one bit per decoded clause, in decoding order. -/
theorem column_eq (i : ℕ) (b : Bool) (w : List Bool) (cur : Clause) :
    column b (i + 1) w (i + 1 - cur.length) (slotMatches i b cur.reverse) =
      (decodeAux w cur).map (slotMatches i b) := by
  induction w, cur using decodeAux.induct with
  | case1 r cur ih =>
    simp only [column, decodeAux, List.map_cons]
    exact congrArg (slotMatches i b cur.reverse :: ·) (by simpa [slotMatches] using ih)
  | case2 r cur ih =>
    simp only [column, decodeAux]
    have hl : i + 1 - cur.length - 1 = i + 1 - (none :: cur).length := by simp; omega
    rw [hl, ← ih, List.reverse_cons, slotMatches_snoc]
    simp
  | case3 s r cur ih =>
    simp only [column, decodeAux]
    have hl : i + 1 - cur.length - 1 = i + 1 - ((some (!s)) :: cur).length := by simp; omega
    rw [hl, ← ih, List.reverse_cons, slotMatches_snoc]
    simp only [List.length_reverse, beq_eq_decide, Option.some.injEq, eq_comm]
  | case4 w cur h1 h2 h3 =>
    rcases w with _ | ⟨a, _ | ⟨b', r⟩⟩
    · rfl
    · cases a <;> rfl
    · cases a <;> cases b' <;> simp_all


/-! A bounded TM2 implementation of the raw literal-column scan. -/

open Turing Function MetaMathlibExt.TM2Program

inductive K | inp | leftN | spent | output deriving DecidableEq
inductive Lab
  | first (sign hit : Bool) | second (sign hit a : Bool)
  | slot (sign hit matchesSlot : Bool) | reset (sign : Bool) | done
  deriving DecidableEq

abbrev Γ (_ : K) := Bool

def st (w : List Bool) (left used : ℕ) (out : List Bool) : ∀ k : K, List (Γ k)
  | .inp => w
  | .leftN => cnt true left
  | .spent => cnt true used
  | .output => out

def readBit (next : Bool → Lab) : TM2.Stmt Γ Lab Bool :=
  .peek .inp (fun _ v => v.isSome) <| .branch id
    (.pop .inp (fun _ v => v.getD false) (.goto next)) (.goto fun _ => .done)

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .first b h => readBit (Lab.second b h)
  | .second b h a => .peek .inp (fun _ v => v.isSome) <| .branch id
      (.pop .inp (fun _ v => v.getD false) <| .branch (fun v => !a && !v)
        (.push .output (fun _ => h) (.goto fun _ => .reset b))
        (.goto fun v => .slot b h (a && b == !v))) (.goto fun _ => .done)
  | .slot b h g => .pop .leftN (fun _ v => v.isSome) <| .branch id
      (.push .spent (fun _ => true) <| .peek .leftN (fun _ v => v.isNone) <|
        .goto fun last => .first b (h || (last && g))) (.goto fun _ => .first b h)
  | .reset b => xfer .spent [⟨.leftN, true⟩] (.reset b) (.first b false)
  | .done => .halt

private theorem update_inp (w w' : List Bool) (l u : ℕ) (o : List Bool) :
    update (st w l u o) .inp w' = st w' l u o := by funext i; cases i <;> rfl
private theorem update_out (w : List Bool) (l u : ℕ) (o o' : List Bool) :
    update (st w l u o) .output o' = st w l u o' := by funext i; cases i <;> rfl
private theorem update_left (w : List Bool) (l l' u : ℕ) (o : List Bool) :
    update (st w l u o) .leftN (cnt true l') = st w l' u o := by funext i; cases i <;> rfl
private theorem update_spent (w : List Bool) (l u u' : ℕ) (o : List Bool) :
    update (st w l u o) .spent (cnt true u') = st w l u' o := by funext i; cases i <;> rfl

private theorem run_first {b h a v : Bool} {w : List Bool} {l u : ℕ} {o : List Bool} :
    Run prog 1 ⟨some (.first b h), v, st (a :: w) l u o⟩
      ⟨some (.second b h a), a, st w l u o⟩ := by
  apply Run.single
  change (⟨some (.second b h a), a, update (st (a :: w) l u o) .inp w⟩ : TM2.Cfg Γ Lab Bool) = _
  rw [update_inp]

private theorem run_terminator {b h v : Bool} {w : List Bool} {l u : ℕ} {o : List Bool} :
    Run prog 1 ⟨some (.second b h false), v, st (false :: w) l u o⟩
      ⟨some (.reset b), false, st w l u (h :: o)⟩ := by
  apply Run.single
  change (⟨some (.reset b), false, update (update (st (false :: w) l u o) .inp w) .output
    (h :: o)⟩ : TM2.Cfg Γ Lab Bool) = _
  rw [update_inp, update_out]

private theorem run_data {b h a s v : Bool} {w : List Bool} {l u : ℕ} {o : List Bool}
    (hn : (!a && !s) = false) :
    Run prog 1 ⟨some (.second b h a), v, st (s :: w) l u o⟩
      ⟨some (.slot b h (a && b == !s)), s, st w l u o⟩ := by
  apply Run.single
  simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some,
    Option.getD_some, List.tail_cons, hn, Bool.cond_false]
  change (⟨some (.slot b h (a && b == !s)), s, update (st (s :: w) l u o) .inp w⟩ :
    TM2.Cfg Γ Lab Bool) = _
  rw [update_inp]

private theorem run_slot (b h g v : Bool) (w : List Bool) (l u : ℕ) (o : List Bool) :
    ∃ v', Run prog 1 ⟨some (.slot b h g), v, st w l u o⟩
      ⟨some (.first b (h || ((l == 1) && g))), v', st w (l - 1) (u + min l 1) o⟩ := by
  cases l with
  | zero =>
    refine ⟨false, Run.single ?_⟩
    change (⟨some (.first b h), false, update (st w 0 u o) .leftN (cnt true 0)⟩ :
      TM2.Cfg Γ Lab Bool) = _
    rw [update_left]
    simp
  | succ l =>
    cases l with
    | zero =>
      refine ⟨true, Run.single ?_⟩
      change (⟨some (.first b (h || g)), true, update (update (st w 1 u o) .leftN
          (cnt true 0)) .spent (cnt true (u + 1))⟩ : TM2.Cfg Γ Lab Bool) = _
      rw [update_left, update_spent]
      rfl
    | succ l =>
      refine ⟨false, Run.single ?_⟩
      change (⟨some (.first b (h || false)), false, update (update (st w (l + 2) u o) .leftN
          (cnt true (l + 1))) .spent (cnt true (u + 1))⟩ : TM2.Cfg Γ Lab Bool) = _
      rw [update_left, update_spent]
      simp

private theorem run_reset (b v : Bool) (w : List Bool) (l u : ℕ) (o : List Bool) :
    Run prog (u + 1) ⟨some (.reset b), v, st w l u o⟩
      ⟨some (.first b false), false, st w (l + u) 0 o⟩ := by
  have h := xfer_run (M := prog) (self := Lab.reset b) (next := Lab.first b false)
    (k := K.spent) (ps := [⟨K.leftN, true⟩]) rfl (single_nodupKeys true) (by decide)
    true u v (st w l u o) rfl
  have hst : addU [⟨K.leftN, true⟩] u (update (st w l u o) K.spent []) = st w (l+u) 0 o := by
    rw [show ([] : List Bool) = cnt true 0 from rfl, update_spent]
    funext k
    cases k
    · rw [addU_single_ne _ _ _ (by decide)]; rfl
    · rw [addU_single_self]; change cnt true u ++ cnt true l = cnt true (l + u)
      rw [cnt_add, Nat.add_comm]
    · rw [addU_single_ne _ _ _ (by decide)]; rfl
    · rw [addU_single_ne _ _ _ (by decide)]; rfl
  rw [hst] at h
  exact h

/- From a split countdown, the column scan appends closed-clause bits in reverse onto `o`.
It runs in at most `(reset + 3) * w.length + 1` steps. -/
theorem run (w : List Bool) (sign hit v : Bool) (reset l u : ℕ) (o : List Bool)
    (hlu : l + u = reset) :
    ∃ lf us, lf + us = reset ∧
      RunLe prog ((reset + 3) * w.length + 1) ⟨some (.first sign hit), v, st w l u o⟩
        ⟨some .done, false, st [] lf us ((column sign reset w l hit).reverse ++ o)⟩ := by
  induction w, l, hit using (column.induct sign reset) generalizing u v o with
  | case1 w l hit ih =>
    obtain ⟨lf, us, hfinal, hr⟩ := ih false 0 (hit :: o) (by omega)
    have hp := run_first (b := sign) (h := hit) (a := false) (v := v)
      (w := false :: w) (l := l) (u := u) (o := o)
    have hq := run_terminator (b := sign) (h := hit) (v := false)
      (w := w) (l := l) (u := u) (o := o)
    have hrest := run_reset sign false w l u (hit :: o)
    rw [hlu] at hrest
    have hseq := ((hp.trans hq).trans hrest).le le_rfl |>.trans hr
    refine ⟨lf, us, hfinal, ?_⟩
    simpa only [column, List.reverse_cons, List.append_assoc, List.singleton_append] using
      hseq.mono (B' := (reset + 3) * (false :: false :: w).length + 1)
        (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega)
  | case2 w l hit ih =>
    obtain ⟨v', hs⟩ := run_slot sign hit false true w l u o
    have hskip : l - 1 + (u + min l 1) = reset := by omega
    obtain ⟨lf, us, hfinal, hr⟩ := ih v' (u + min l 1) o hskip
    simp only [Bool.and_false, Bool.or_false] at hs
    have hp := run_first (b := sign) (h := hit) (a := false) (v := v)
      (w := true :: w) (l := l) (u := u) (o := o)
    have hq := run_data (b := sign) (h := hit) (a := false) (s := true) (v := false)
      (w := w) (l := l) (u := u) (o := o) rfl
    have he : (false && sign == !true) = false := rfl
    rw [he] at hq
    refine ⟨lf, us, hfinal, ?_⟩
    simpa only [column] using (((hp.trans hq).trans hs).le le_rfl |>.trans hr).mono
      (B' := (reset + 3) * (false :: true :: w).length + 1)
      (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega)
  | case3 s w l hit ih =>
    obtain ⟨v', hs⟩ := run_slot sign hit (sign == !s) s w l u o
    have hskip : l - 1 + (u + min l 1) = reset := by omega
    obtain ⟨lf, us, hfinal, hr⟩ := ih v' (u + min l 1) o hskip
    have hp := run_first (b := sign) (h := hit) (a := true) (v := v)
      (w := s :: w) (l := l) (u := u) (o := o)
    have hq := run_data (b := sign) (h := hit) (a := true) (s := s) (v := true)
      (w := w) (l := l) (u := u) (o := o) rfl
    simp only [Bool.true_and] at hq
    refine ⟨lf, us, hfinal, ?_⟩
    simpa only [column] using (((hp.trans hq).trans hs).le le_rfl |>.trans hr).mono
      (B' := (reset + 3) * (true :: s :: w).length + 1)
      (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega)
  | case4 w l hit h1 h2 h3 =>
    rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
    · refine ⟨l,u,hlu, ?_⟩
      exact (Run.single rfl : Run prog 1 ⟨some (.first sign hit), v, st [] l u o⟩
        ⟨some .done, false, st [] l u o⟩).le (by simp)
    · have h : Run prog 1 ⟨some (.second sign hit a), a, st [] l u o⟩
          ⟨some .done, false, st [] l u o⟩ := Run.single rfl
      have hp := run_first (b := sign) (h := hit) (a := a) (v := v)
        (w := []) (l := l) (u := u) (o := o)
      refine ⟨l,u,hlu, ?_⟩
      cases a <;> exact (hp.trans h).le (by simp)
    · cases a <;> cases b <;> simp_all

end DenseLiteralColumn

end CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal
