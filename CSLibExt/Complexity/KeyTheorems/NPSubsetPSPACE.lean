/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.CookLevin.Precompute
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.DeriveFintype

/-!
# NP is contained in PSPACE

Every language in the canonical `NP` class (polynomial-time verifiable on Mathlib's multi-stack
machines, `Turing.FinTM2`) is in `PSPACE` (decidable in polynomial space on CSLib's multi-tape
machines). The proof enumerates verifier witnesses in polynomial space, in two steps.

* A multi-tape machine simulates a multi-stack machine. Each stack is kept on a group of tapes,
  one tape for each possible symbol code, and the code of a stack symbol
  (`MetaMathlibExt.TM2Recursive.code`) is written one-hot across the group; the heads of a group
  stand just above the top of its stack. A push takes one step, a peek or a pop two, so every
  head stays between cell `-1` and the largest stack height reached, and the space used is
  bounded by the number of tapes times that height plus a constant. The machine first copies its
  input, reversed, onto the input stack of the simulated machine, and when the simulated machine
  halts it outputs one bit read from the internal state.
* A multi-stack decider for a language in `NP`, given by a witness bound `p` and a verifier `R`
  computed by a multi-stack machine `M` in polynomial time. The decider copies its input `x`,
  computes `p(|x|)` in unary by Horner's rule (`Cslib.Complexity.CookLevin.Precompute.hornVal`)
  and then runs through all witnesses `w` with `|w| ≤ p(|x|)` in the order of the bijective
  base-two numeration. For each witness it pushes the canonical encoding of `(x, w)` on the input
  stack of `M`, runs `M` as a sub-machine and reads its output bit. It accepts at the first
  accepted witness and rejects after the last one. Every segment of the run between two
  witnesses is polynomially long and starts with polynomially bounded stacks, so the stacks stay
  polynomially bounded along the whole run.

## Main results

- `np_subset_pspace`: `NP ⊆ PSPACE`.

## References

- S. Arora and B. Barak, Computational Complexity: A Modern Approach, Cambridge University Press,
  2009, Theorem 4.14 (NP ⊆ PSPACE).
- C. H. Papadimitriou, Computational Complexity, Addison-Wesley, 1994, Theorem 7.2.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.NPSubsetPSPACE

/-! ### A multi-tape machine simulating a multi-stack machine -/

section Simulation

open Turing MetaMathlibExt.TM2Recursive

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin FinTM2.kDecidableEq

variable (tm : FinTM2)

/-! ### Tapes -/

private def Bm : ℕ := Finset.univ.sup fun k => (symList tm k).length

private abbrev Tp := tm.K × Fin (Bm tm + 1)

private abbrev nT : ℕ := Fintype.card (Tp tm)

private def idx : Tp tm ≃ Fin (nT tm) := Fintype.equivFin _

private theorem code_le (k : tm.K) (a : tm.Γ k) :
    MetaMathlibExt.TM2Recursive.code tm k a ≤ Bm tm := by
  classical
  unfold MetaMathlibExt.TM2Recursive.code
  refine (List.idxOf_le_length).trans ?_
  exact Finset.le_sup (f := fun k => (symList tm k).length) (Finset.mem_univ k)

open scoped Classical in
/-- The statements of the program of the machine, together with all their sub-statements. -/
private def allStmts : Finset (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  Finset.univ.biUnion fun l => TM2.stmts₁ (tm.m l)

private abbrev Q := {q // q ∈ allStmts tm}

private theorem m_mem (l : tm.Λ) : tm.m l ∈ allStmts tm := by
  classical
  exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, TM2.stmts₁_self⟩

private instance : Inhabited (Q tm) := ⟨⟨tm.m tm.main, m_mem tm _⟩⟩

private theorem sub_mem {q q' : TM2.Stmt tm.Γ tm.Λ tm.σ} (h : q ∈ allStmts tm)
    (h' : q' ∈ TM2.stmts₁ q) : q' ∈ allStmts tm := by
  classical
  unfold allStmts at *
  obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 h
  exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, TM2.stmts₁_trans hl h'⟩

open scoped Classical in
private def toQ (q : TM2.Stmt tm.Γ tm.Λ tm.σ) : Q tm :=
  if h : q ∈ allStmts tm then ⟨q, h⟩ else default

private theorem toQ_val {q : TM2.Stmt tm.Γ tm.Λ tm.σ} (h : q ∈ allStmts tm) :
    toQ tm q = ⟨q, h⟩ := by
  simp [toQ, h]

private inductive Ctl (tm : FinTM2)
  | load
  | run (q : Q tm) (v : tm.σ)
  | back (q : Q tm) (v : tm.σ)

private instance : Finite (Ctl tm) :=
  Finite.of_injective
    (fun c : Ctl tm => match c with
      | .load => (none : Option (Bool × Q tm × tm.σ))
      | .run q v => some (true, q, v)
      | .back q v => some (false, q, v))
    (by rintro (_ | ⟨q, v⟩ | ⟨q, v⟩) (_ | ⟨q', v'⟩ | ⟨q', v'⟩) h <;> simp_all)

/-- Reads a column of one-hot cells back as a code; a blank column reads as no code. -/
private def readCol (r : Fin (Bm tm + 1) → Option Bool) : Option ℕ :=
  if r 0 = none then none else some (∑ j, if r j = some true then j.val else 0)

private theorem readCol_col {c : ℕ} (hc : c ≤ Bm tm) :
    readCol tm (fun j => some (decide (j.val = c))) = some c := by
  simp only [readCol, reduceCtorEq, ite_false, Option.some.injEq, decide_eq_true_eq]
  rw [Finset.sum_eq_single ⟨c, by omega⟩]
  · simp
  · intro b _ hb
    have : b.val ≠ c := fun h => hb (Fin.ext h)
    simp [this]
  · simp

private theorem readCol_none : readCol tm (fun _ => none) = none := by simp [readCol]

/-- A stack of codes on a tape column: cells `0, …, |l| - 1` hold the reversed list. -/
private def stTape (l : List ℕ) (j : Fin (Bm tm + 1)) (z : ℤ) : Option Bool :=
  if 0 ≤ z then (l.reverse[z.toNat]?).map fun c => decide (j.val = c) else none

private theorem stTape_nil (j : Fin (Bm tm + 1)) : stTape tm [] j = fun _ => none := by
  funext z; simp [stTape]

private theorem stTape_push (l : List ℕ) (c : ℕ) (j : Fin (Bm tm + 1)) :
    Function.update (stTape tm l j) (l.length : ℤ) (some (decide (j.val = c))) =
      stTape tm (c :: l) j := by
  funext z
  by_cases hz : z = l.length
  · subst hz; simp [stTape]
  · rw [Function.update_of_ne hz]
    unfold stTape
    split_ifs with h0
    · congr 1
      rw [List.reverse_cons, List.getElem?_append]
      split_ifs with hl
      · rfl
      · have : z.toNat ≠ l.length := by omega
        simp only [List.length_reverse] at hl
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_singleton]
        simp [show z.toNat - l.length ≠ 0 by omega]
    · rfl

private theorem stTape_pop (a : ℕ) (t : List ℕ) (j : Fin (Bm tm + 1)) :
    Function.update (stTape tm (a :: t) j) (t.length : ℤ) none = stTape tm t j := by
  funext z
  by_cases hz : z = t.length
  · subst hz; simp [stTape]
  · rw [Function.update_of_ne hz]
    unfold stTape
    split_ifs with h0
    · congr 1
      rw [List.reverse_cons, List.getElem?_append]
      split_ifs with hl
      · rfl
      · simp only [List.length_reverse] at hl
        have h1 : z.toNat - t.length ≠ 0 := by omega
        rw [List.getElem?_eq_none (l := t.reverse) (by simp; omega)]
        simp [h1]
    · rfl

private theorem stTape_top (a : ℕ) (t : List ℕ) (j : Fin (Bm tm + 1)) :
    stTape tm (a :: t) j (t.length : ℤ) = some (decide (j.val = a)) := by
  simp [stTape]

private theorem stTape_neg (l : List ℕ) (j : Fin (Bm tm + 1)) : stTape tm l j (-1) = none := by
  simp [stTape]

/-! ### The simulating machine -/

variable (ι : Bool → tm.Γ tm.k₀) (out : tm.σ → Bool)

private abbrev WOp := Option (Option ℕ) × SignType

private def nop : tm.K → WOp := fun _ => (none, 0)

private def act (st : Option (Ctl tm)) (im : SignType) (w : tm.K → WOp) (o : Option Bool) :
    Action (nT tm) Bool (Ctl tm) :=
  ⟨im, fun i => ((w ((idx tm).symm i).1).1.map
      (Option.map fun c => decide (((idx tm).symm i).2.val = c)), (w ((idx tm).symm i).1).2),
    o, st⟩

private def rd (r : Fin (nT tm) → Option Bool) (k : tm.K) : Option ℕ :=
  readCol tm fun j => r (idx tm (k, j))

private def tr (c : Ctl tm) (a : Option Bool) (r : Fin (nT tm) → Option Bool) :
    Action (nT tm) Bool (Ctl tm) :=
  match c with
  | .load =>
    match a with
    | some b => act tm (some .load) 1
        (Function.update (nop tm) tm.k₀ (some (some (code tm tm.k₀ (ι b))), 1)) none
    | none => act tm (some (.run (toQ tm (tm.m tm.main)) tm.initialState)) 0 (nop tm) none
  | .run q v =>
    match q.val with
    | .push k f q' => act tm (some (.run (toQ tm q') v)) 0
        (Function.update (nop tm) k (some (some (code tm k (f v))), 1)) none
    | .peek k _ _ => act tm (some (.back q v)) 0 (Function.update (nop tm) k (none, -1)) none
    | .pop k _ _ => act tm (some (.back q v)) 0 (Function.update (nop tm) k (none, -1)) none
    | .load g q' => act tm (some (.run (toQ tm q') (g v))) 0 (nop tm) none
    | .branch f q₁ q₂ => act tm (some (.run (toQ tm (cond (f v) q₁ q₂)) v)) 0 (nop tm) none
    | .goto f => act tm (some (.run (toQ tm (tm.m (f v))) v)) 0 (nop tm) none
    | .halt => act tm none 0 (nop tm) (some (out v))
  | .back q v =>
    match q.val with
    | .peek k f q' => act tm (some (.run (toQ tm q') (f v ((rd tm r k).bind (decode tm k))))) 0
        (Function.update (nop tm) k (none, 1)) none
    | .pop k f q' => act tm (some (.run (toQ tm q') (f v ((rd tm r k).bind (decode tm k))))) 0
        (Function.update (nop tm) k (if (rd tm r k).isSome then (some none, 0) else (none, 1)))
        none
    | _ => act tm none 0 (nop tm) none

private def sim : MultiTapeTM (nT tm) Bool (Ctl tm) := MultiTapeTM.ofTr .load (tr tm ι out)

private theorem sim_step {x : List Bool} (c : Ctl tm) (cfg : Cfg (nT tm) Bool (Ctl tm) x)
    (h : cfg.state = some c) :
    (sim tm ι out).step cfg = (tr tm ι out c cfg.inputSymbol cfg.workTapeSymbols).apply cfg := by
  rw [sim, Cslib.Turing.MultiTapeTM.step_ofTr]
  simp [Cslib.Turing.MultiTapeTM.stepWith, h]

/-! ### Configurations holding coded stacks -/

variable {x : List Bool}

private def view (st : Option (Ctl tm)) (ip : Fin (x.length + 2)) (S : tm.K → List ℕ) (d : tm.K → ℤ)
    (o : List Bool) : Cfg (nT tm) Bool (Ctl tm) x :=
  ⟨st, ip, fun i => stTape tm (S ((idx tm).symm i).1) ((idx tm).symm i).2,
    fun i => ((S ((idx tm).symm i).1).length : ℤ) + d ((idx tm).symm i).1, o⟩

private def wr (op : Option (Option ℕ)) (tape : ℤ → Option Bool) (z : ℤ) (j : Fin (Bm tm + 1)) :
    ℤ → Option Bool :=
  match op with
  | none => tape
  | some oc => Function.update tape z (oc.map fun c => decide (j.val = c))

private theorem act_apply (st : Option (Ctl tm)) (im : SignType) (w : tm.K → WOp) (o : Option Bool)
    (st₀ : Option (Ctl tm)) (ip : Fin (x.length + 2)) (S S' : tm.K → List ℕ) (d d' : tm.K → ℤ)
    (o₀ : List Bool)
    (ht : ∀ k j, wr tm (w k).1 (stTape tm (S k) j) ((S k).length + d k) j = stTape tm (S' k) j)
    (hp : ∀ k, ((S k).length : ℤ) + d k + ((w k).2 : ℤ) = (S' k).length + d' k) :
    (act tm st im w o).apply (view tm st₀ ip S d o₀) =
      view tm st (moveInputPos ip im) S' d' (o₀ ++ o.toList) := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    obtain ⟨⟨k, j⟩, rfl⟩ := (idx tm).surjective i
    have := ht k j
    simp only [Action.apply, act, view, Equiv.symm_apply_apply] at this ⊢
    cases h : (w k).1 <;> simp_all [wr]
  · funext i
    obtain ⟨⟨k, j⟩, rfl⟩ := (idx tm).surjective i
    simp only [Action.apply, act, view, Equiv.symm_apply_apply]
    exact hp k

private theorem view_symbols (st : Option (Ctl tm)) (ip : Fin (x.length + 2)) (S : tm.K → List ℕ)
    (d : tm.K → ℤ) (o : List Bool) (k : tm.K) :
    rd tm (view tm st ip S d o).workTapeSymbols k =
      readCol tm fun j => stTape tm (S k) j ((S k).length + d k) := by
  simp [rd, view, Cfg.workTapeSymbols]

private theorem rd_top (st : Option (Ctl tm)) (ip : Fin (x.length + 2)) (S : tm.K → List ℕ)
    (k : tm.K) (o : List Bool) (hS : ∀ c ∈ S k, c ≤ Bm tm) :
    rd tm (view tm st ip S (Function.update 0 k (-1)) o).workTapeSymbols k = (S k).head? := by
  rw [view_symbols]
  simp only [Function.update_self]
  cases h : S k with
  | nil => simp [stTape_neg, readCol_none]
  | cons a t =>
    have : ((a :: t).length : ℤ) + -1 = t.length := by simp
    rw [this]
    simp only [stTape_top]
    exact readCol_col tm (hS a (by simp [h]))

/-! ### Runs inside a window -/

private def Win (H : ℕ) (c : Cfg (nT tm) Bool (Ctl tm) x) : Prop :=
  ∀ i, -1 ≤ c.workTapePos i ∧ c.workTapePos i ≤ H

private def RW (H : ℕ) (c d : Cfg (nT tm) Bool (Ctl tm) x) : Prop :=
  ∃ t, (sim tm ι out).runFrom c t = d ∧ ∀ s ≤ t, Win tm H ((sim tm ι out).runFrom c s)

variable {tm ι out}

private theorem RW.refl {H : ℕ} {c : Cfg (nT tm) Bool (Ctl tm) x} (h : Win tm H c) :
    RW tm ι out H c c :=
  ⟨0, rfl, fun s hs => by rw [Nat.le_zero.1 hs]; exact h⟩

private theorem RW.trans {H : ℕ} {c d e : Cfg (nT tm) Bool (Ctl tm) x} (h₁ : RW tm ι out H c d)
    (h₂ : RW tm ι out H d e) : RW tm ι out H c e := by
  obtain ⟨t₁, rfl, w₁⟩ := h₁
  obtain ⟨t₂, rfl, w₂⟩ := h₂
  refine ⟨t₁ + t₂, Turing.MultiTapeTM.runFrom_add _ _ _, fun s hs => ?_⟩
  by_cases h : s ≤ t₁
  · exact w₁ s h
  · have := w₂ (s - t₁) (by omega)
    rwa [← Turing.MultiTapeTM.runFrom_add, Nat.add_sub_cancel' (by omega)] at this

private theorem RW.head {H : ℕ} {c d e : Cfg (nT tm) Bool (Ctl tm) x} (hc : Win tm H c)
    (h₁ : (sim tm ι out).step c = d) (h₂ : RW tm ι out H d e) : RW tm ι out H c e := by
  refine RW.trans ⟨1, ?_, fun s hs => ?_⟩ h₂
  · simpa [MultiTapeTM.runFrom] using h₁
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl
    · exact hc
    · have := h₂.choose_spec.2 0 (Nat.zero_le _)
      simpa [MultiTapeTM.runFrom, h₁] using this

variable (tm ι out)

private theorem win_view {H : ℕ} (st : Option (Ctl tm)) (ip : Fin (x.length + 2))
    (S : tm.K → List ℕ)
    (d : tm.K → ℤ) (o : List Bool) (h : ∀ k, -1 ≤ (S k).length + d k ∧ (S k).length + d k ≤ H) :
    Win tm H (view tm st ip S d o) := fun _ => h _

/-- Target of the simulation of one statement. -/
private def target (r : CodedCfg tm) (ip : Fin (x.length + 2)) (o : List Bool) :
    Cfg (nT tm) Bool (Ctl tm) x :=
  match r with
  | (some l, v', S') => view tm (some (.run (toQ tm (tm.m l)) v')) ip S' 0 o
  | (none, v', S') => view tm none ip S' 0 (o ++ [out v'])

private theorem mem_stmts₁_push {k : tm.K} {f : tm.σ → tm.Γ k} {q : TM2.Stmt tm.Γ tm.Λ tm.σ} :
    q ∈ TM2.stmts₁ (TM2.Stmt.push k f q) := by
  classical
  simp only [TM2.stmts₁]
  exact Finset.mem_insert_of_mem TM2.stmts₁_self

private theorem mem_stmts₁_peek {k : tm.K} {f : tm.σ → Option (tm.Γ k) → tm.σ}
    {q : TM2.Stmt tm.Γ tm.Λ tm.σ} : q ∈ TM2.stmts₁ (TM2.Stmt.peek k f q) := by
  classical
  simp only [TM2.stmts₁]
  exact Finset.mem_insert_of_mem TM2.stmts₁_self

private theorem mem_stmts₁_pop {k : tm.K} {f : tm.σ → Option (tm.Γ k) → tm.σ}
    {q : TM2.Stmt tm.Γ tm.Λ tm.σ} : q ∈ TM2.stmts₁ (TM2.Stmt.pop k f q) := by
  classical
  simp only [TM2.stmts₁]
  exact Finset.mem_insert_of_mem TM2.stmts₁_self

private theorem mem_stmts₁_load {g : tm.σ → tm.σ} {q : TM2.Stmt tm.Γ tm.Λ tm.σ} :
    q ∈ TM2.stmts₁ (TM2.Stmt.load g q) := by
  classical
  simp only [TM2.stmts₁]
  exact Finset.mem_insert_of_mem TM2.stmts₁_self

private theorem mem_stmts₁_branch {f : tm.σ → Bool} {q₁ q₂ : TM2.Stmt tm.Γ tm.Λ tm.σ} (b : Bool) :
    cond b q₁ q₂ ∈ TM2.stmts₁ (TM2.Stmt.branch f q₁ q₂) := by
  classical
  simp only [TM2.stmts₁]
  cases b
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self)
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self)

private theorem run_stmt (H : ℕ) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (hq : q ∈ allStmts tm) (v : tm.σ)
    (S : tm.K → List ℕ) (hS : ∀ k, ∀ c ∈ S k, c ≤ Bm tm)
    (hH : ∀ k, (S k).length + MetaMathlibExt.TM2Composition.pushes q ≤ H)
    (ip : Fin (x.length + 2)) (o : List Bool) :
    RW tm ι out H (view tm (some (.run (toQ tm q) v)) ip S 0 o)
      (target tm out (stepAuxC tm q v S) ip o) := by
  have win0 : ∀ (S : tm.K → List ℕ) st (o : List Bool), (∀ k, (S k).length ≤ H) →
      Win tm H (view tm st ip S 0 o) := fun S st o h =>
    win_view tm st ip S 0 o fun k => ⟨by simp only [Pi.zero_apply, add_zero]; omega,
      by simpa using h k⟩
  induction q generalizing v S with
  | push k f q ih =>
    have hq' := sub_mem tm hq (mem_stmts₁_push tm)
    have hS' : ∀ k', ∀ c ∈ Function.update S k (code tm k (f v) :: S k) k', c ≤ Bm tm := by
      intro k' c hc
      by_cases h : k' = k
      · subst h; simp only [Function.update_self, List.mem_cons] at hc
        rcases hc with rfl | hc
        exacts [code_le tm _ _, hS _ c hc]
      · rw [Function.update_of_ne h] at hc; exact hS k' c hc
    have hH' : ∀ k', (Function.update S k (code tm k (f v) :: S k) k').length +
        MetaMathlibExt.TM2Composition.pushes q ≤ H := by
      intro k'
      have := hH k'
      simp only [MetaMathlibExt.TM2Composition.pushes] at this
      by_cases h : k' = k
      · subst h; simp; omega
      · rw [Function.update_of_ne h]; omega
    refine RW.head (win0 S _ o fun k' => by have := hH k'; omega) ?_ (ih hq' v _ hS' hH')
    rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
    simp only [tr]
    have := act_apply tm (some (.run (toQ tm q) v)) 0
      (Function.update (nop tm) k (some (some (code tm k (f v))), 1)) none
      (some (.run ⟨_, hq⟩ v)) ip S (Function.update S k (code tm k (f v) :: S k)) 0 0 o
      (fun k' j => by
        by_cases h : k' = k
        · subst h; simp [wr, stTape_push]
        · simp [wr, nop, Function.update_of_ne h])
      (fun k' => by
        by_cases h : k' = k
        · subst h; simp
        · simp [nop, Function.update_of_ne h])
    simpa using this
  | peek k f q ih =>
    have hq' := sub_mem tm hq (mem_stmts₁_peek tm)
    have hH' : ∀ k', (S k').length + MetaMathlibExt.TM2Composition.pushes q ≤ H := fun k' => by
      simpa [MetaMathlibExt.TM2Composition.pushes] using hH k'
    have e1 : (sim tm ι out).step (view tm (some (.run (toQ tm (.peek k f q)) v)) ip S 0 o) =
        view tm (some (.back ⟨_, hq⟩ v)) ip S (Function.update 0 k (-1)) o := by
      rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
      simp only [tr]
      simpa using act_apply tm (some (.back ⟨_, hq⟩ v)) 0
        (Function.update (nop tm) k (none, -1)) none (some (.run ⟨_, hq⟩ v)) ip S S 0
        (Function.update 0 k (-1)) o
        (fun k' j => by
          by_cases h : k' = k
          · subst h; simp [wr]
          · simp [wr, nop, Function.update_of_ne h])
        (fun k' => by
          by_cases h : k' = k
          · subst h; simp
          · simp [nop, Function.update_of_ne h])
    have e2 : (sim tm ι out).step
        (view tm (some (.back ⟨_, hq⟩ v)) ip S (Function.update 0 k (-1)) o) =
        view tm (some (.run (toQ tm q) (f v (readTop tm k S)))) ip S 0 o := by
      rw [sim_step tm ι out _ _ rfl]
      simp only [tr]
      rw [rd_top tm _ ip S k o (hS k)]
      simpa [readTop] using act_apply tm (some (.run (toQ tm q) (f v (readTop tm k S)))) 0
        (Function.update (nop tm) k (none, 1)) none (some (.back ⟨_, hq⟩ v)) ip S S
        (Function.update 0 k (-1)) 0 o
        (fun k' j => by
          by_cases h : k' = k
          · subst h; simp [wr]
          · simp [wr, nop, Function.update_of_ne h])
        (fun k' => by
          by_cases h : k' = k
          · subst h; simp
          · simp [nop, Function.update_of_ne h])
    have wb : Win tm H (view tm (some (.back ⟨_, hq⟩ v)) ip S (Function.update 0 k (-1)) o) :=
      win_view tm _ ip S _ o fun k' => by
        have := hH' k'
        by_cases h : k' = k
        · subst h; simp; omega
        · simp [Function.update_of_ne h]; omega
    refine RW.head (win0 S _ o fun k' => by have := hH' k'; omega) e1 (RW.head wb e2 ?_)
    simpa [stepAuxC] using ih hq' _ S hS hH'
  | pop k f q ih =>
    have hq' := sub_mem tm hq (mem_stmts₁_pop tm)
    have hH' : ∀ k', (S k').length + MetaMathlibExt.TM2Composition.pushes q ≤ H := fun k' => by
      simpa [MetaMathlibExt.TM2Composition.pushes] using hH k'
    have e1 : (sim tm ι out).step (view tm (some (.run (toQ tm (.pop k f q)) v)) ip S 0 o) =
        view tm (some (.back ⟨_, hq⟩ v)) ip S (Function.update 0 k (-1)) o := by
      rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
      simp only [tr]
      simpa using act_apply tm (some (.back ⟨_, hq⟩ v)) 0
        (Function.update (nop tm) k (none, -1)) none (some (.run ⟨_, hq⟩ v)) ip S S 0
        (Function.update 0 k (-1)) o
        (fun k' j => by
          by_cases h : k' = k
          · subst h; simp [wr]
          · simp [wr, nop, Function.update_of_ne h])
        (fun k' => by
          by_cases h : k' = k
          · subst h; simp
          · simp [nop, Function.update_of_ne h])
    have e2 : (sim tm ι out).step
        (view tm (some (.back ⟨_, hq⟩ v)) ip S (Function.update 0 k (-1)) o) =
        view tm (some (.run (toQ tm q) (f v (readTop tm k S)))) ip
          (Function.update S k (S k).tail) 0 o := by
      rw [sim_step tm ι out _ _ rfl]
      simp only [tr]
      rw [rd_top tm _ ip S k o (hS k)]
      cases hk : S k with
      | nil =>
        have hu : Function.update S k [] = S := by rw [← hk]; exact Function.update_eq_self _ _
        simpa [readTop, hk, hu] using act_apply tm
          (some (.run (toQ tm q) (f v (readTop tm k S)))) 0
          (Function.update (nop tm) k (none, 1)) none (some (.back ⟨_, hq⟩ v)) ip S S
          (Function.update 0 k (-1)) 0 o
          (fun k' j => by
            by_cases h : k' = k
            · subst h; simp [wr]
            · simp [wr, nop, Function.update_of_ne h])
          (fun k' => by
            by_cases h : k' = k
            · subst h; simp [hk]
            · simp [nop, Function.update_of_ne h])
      | cons a t =>
        simpa [readTop, hk] using act_apply tm
          (some (.run (toQ tm q) (f v (readTop tm k S)))) 0
          (Function.update (nop tm) k (some none, 0)) none (some (.back ⟨_, hq⟩ v)) ip S
          (Function.update S k t) (Function.update 0 k (-1)) 0 o
          (fun k' j => by
            by_cases h : k' = k
            · subst h
              simp [wr, hk, stTape_pop]
            · simp [wr, nop, Function.update_of_ne h])
          (fun k' => by
            by_cases h : k' = k
            · subst h; simp [hk]
            · simp [nop, Function.update_of_ne h])
    have wb : Win tm H (view tm (some (.back ⟨_, hq⟩ v)) ip S (Function.update 0 k (-1)) o) :=
      win_view tm _ ip S _ o fun k' => by
        have := hH' k'
        by_cases h : k' = k
        · subst h; simp; omega
        · simp [Function.update_of_ne h]; omega
    have hS' : ∀ k', ∀ c ∈ Function.update S k (S k).tail k', c ≤ Bm tm := by
      intro k' c hc
      by_cases h : k' = k
      · subst h; simp only [Function.update_self] at hc; exact hS _ c (List.mem_of_mem_tail hc)
      · rw [Function.update_of_ne h] at hc; exact hS k' c hc
    have hH'' : ∀ k', (Function.update S k (S k).tail k').length +
        MetaMathlibExt.TM2Composition.pushes q ≤ H := by
      intro k'
      have := hH' k'
      by_cases h : k' = k
      · subst h; simp; omega
      · rw [Function.update_of_ne h]; omega
    refine RW.head (win0 S _ o fun k' => by have := hH' k'; omega) e1 (RW.head wb e2 ?_)
    simpa [stepAuxC] using ih hq' _ _ hS' hH''
  | load g q ih =>
    have hq' := sub_mem tm hq (mem_stmts₁_load tm)
    have hH' : ∀ k', (S k').length + MetaMathlibExt.TM2Composition.pushes q ≤ H := fun k' => by
      simpa [MetaMathlibExt.TM2Composition.pushes] using hH k'
    have e1 : (sim tm ι out).step (view tm (some (.run (toQ tm (.load g q)) v)) ip S 0 o) =
        view tm (some (.run (toQ tm q) (g v))) ip S 0 o := by
      rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
      simp only [tr]
      simpa using act_apply tm (some (.run (toQ tm q) (g v))) 0 (nop tm) none
        (some (.run ⟨_, hq⟩ v)) ip S S 0 0 o (fun k' j => by simp [wr, nop])
        (fun k' => by simp [nop])
    refine RW.head (win0 S _ o fun k' => by have := hH' k'; omega) e1 ?_
    simpa [stepAuxC] using ih hq' _ S hS hH'
  | branch f q₁ q₂ ih₁ ih₂ =>
    have e1 : (sim tm ι out).step
        (view tm (some (.run (toQ tm (.branch f q₁ q₂)) v)) ip S 0 o) =
        view tm (some (.run (toQ tm (cond (f v) q₁ q₂)) v)) ip S 0 o := by
      rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
      simp only [tr]
      simpa using act_apply tm (some (.run (toQ tm (cond (f v) q₁ q₂)) v)) 0 (nop tm) none
        (some (.run ⟨_, hq⟩ v)) ip S S 0 0 o (fun k' j => by simp [wr, nop])
        (fun k' => by simp [nop])
    refine RW.head (win0 S _ o fun k' => by
      have := hH k'; simp only [MetaMathlibExt.TM2Composition.pushes] at this; omega) e1 ?_
    have hm := sub_mem tm hq (mem_stmts₁_branch tm (f v))
    cases hf : f v
    · simp only [hf] at hm ⊢
      simpa [stepAuxC, hf] using ih₂ hm v S hS fun k' => by
        have := hH k'; simp only [MetaMathlibExt.TM2Composition.pushes] at this; omega
    · simp only [hf] at hm ⊢
      simpa [stepAuxC, hf] using ih₁ hm v S hS fun k' => by
        have := hH k'; simp only [MetaMathlibExt.TM2Composition.pushes] at this; omega
  | goto f =>
    have e1 : (sim tm ι out).step (view tm (some (.run (toQ tm (.goto f)) v)) ip S 0 o) =
        view tm (some (.run (toQ tm (tm.m (f v))) v)) ip S 0 o := by
      rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
      simp only [tr]
      simpa using act_apply tm (some (.run (toQ tm (tm.m (f v))) v)) 0 (nop tm) none
        (some (.run ⟨_, hq⟩ v)) ip S S 0 0 o (fun k' j => by simp [wr, nop])
        (fun k' => by simp [nop])
    have w := win0 S (some (.run (toQ tm (tm.m (f v))) v)) o fun k' => by
      have := hH k'; omega
    exact RW.head (win0 S _ o fun k' => by have := hH k'; omega) e1 (by
      simpa [stepAuxC, target] using RW.refl w)
  | halt =>
    have e1 : (sim tm ι out).step (view tm (some (.run (toQ tm .halt) v)) ip S 0 o) =
        view tm none ip S 0 (o ++ [out v]) := by
      rw [sim_step tm ι out _ _ rfl, toQ_val tm hq]
      simp only [tr]
      simpa using act_apply tm none 0 (nop tm) (some (out v))
        (some (.run ⟨_, hq⟩ v)) ip S S 0 0 o (fun k' j => by simp [wr, nop])
        (fun k' => by simp [nop])
    have w := win0 S none (o ++ [out v]) fun k' => by have := hH k'; omega
    exact RW.head (win0 S _ o fun k' => by have := hH k'; omega) e1 (by
      simpa [stepAuxC, target] using RW.refl w)

/-! ### Loading the input -/

private theorem init_eq : (sim tm ι out).initCfg x = view tm (some .load) 1 (fun _ => []) 0 [] := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i z; simp [view, stTape_nil, MultiTapeNTM.initCfg, Cfg.init]
  · funext i; simp [view, MultiTapeNTM.initCfg, Cfg.init]

private def gc (b : Bool) : ℕ := code tm tm.k₀ (ι b)

private theorem load_run (H : ℕ) (hH : x.length ≤ H) :
    ∀ j i (hi : i + j = x.length),
      RW tm ι out H (view tm (some .load) (⟨i + 1, by omega⟩ : Fin (x.length + 2))
          (Function.update (fun _ => []) tm.k₀ ((x.take i).map (gc tm ι)).reverse) 0 [])
        (view tm (some (.run (toQ tm (tm.m tm.main)) tm.initialState))
          (⟨x.length + 1, by omega⟩ : Fin (x.length + 2))
          (Function.update (fun _ => []) tm.k₀ (x.map (gc tm ι)).reverse) 0 []) := by
  have win : ∀ i (_ : i ≤ x.length) st (ip : Fin (x.length + 2)),
      Win tm H (view tm st ip (Function.update (fun _ => []) tm.k₀
        ((x.take i).map (gc tm ι)).reverse) 0 ([] : List Bool)) := by
    intro i hi st ip
    refine win_view tm _ _ _ _ _ fun k => ?_
    by_cases h : k = tm.k₀
    · subst h; simp; omega
    · simp [Function.update_of_ne h]
  intro j
  induction j with
  | zero =>
    intro i hi
    simp only [Nat.add_zero] at hi
    subst hi
    refine RW.head (win _ le_rfl _ _) ?_ (RW.refl (by simpa using win _ le_rfl _ _))
    rw [sim_step tm ι out _ _ rfl]
    have hin : (view tm (x := x) (some .load) ⟨x.length + 1, by omega⟩
        (Function.update (fun _ => []) tm.k₀ ((x.take x.length).map (gc tm ι)).reverse) 0
        []).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr rfl)
    rw [hin]
    simp only [tr, List.take_length]
    simpa using act_apply tm (some (.run (toQ tm (tm.m tm.main)) tm.initialState)) 0 (nop tm)
      none (some .load) ⟨x.length + 1, by omega⟩
      (Function.update (fun _ => []) tm.k₀ (x.map (gc tm ι)).reverse)
      (Function.update (fun _ => []) tm.k₀ (x.map (gc tm ι)).reverse) 0 0 []
      (fun k' j => by simp [wr, nop]) (fun k' => by simp [nop])
  | succ j ih =>
    intro i hi
    have hlt : i < x.length := by omega
    refine RW.head (win i (by omega) _ _) ?_ (ih (i + 1) (by omega))
    rw [sim_step tm ι out _ _ rfl]
    have hin : (view tm (x := x) (some .load) ⟨i + 1, by omega⟩
        (Function.update (fun _ => []) tm.k₀ ((x.take i).map (gc tm ι)).reverse) 0
        []).inputSymbol = some x[i] :=
      inputSymbolInner (cfg := view tm (x := x) (some .load)
        (⟨i + 1, by omega⟩ : Fin (x.length + 2)) _ 0 []) i
        (by simp [view]; omega) hlt
    rw [hin]
    simp only [tr]
    have hmove : moveInputPos (⟨i + 1, by omega⟩ : Fin (x.length + 2)) 1 = ⟨i + 1 + 1, by omega⟩ :=
      moveInputPos_pos_of_ne_right _ (by simp; omega)
    have htake : ((x.take (i + 1)).map (gc tm ι)).reverse =
        gc tm ι x[i] :: ((x.take i).map (gc tm ι)).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.map_append,
        List.reverse_append]
      rfl
    have := act_apply tm (some .load) 1
      (Function.update (nop tm) tm.k₀ (some (some (code tm tm.k₀ (ι x[i]))), 1)) none
      (some .load) (⟨i + 1, by omega⟩ : Fin (x.length + 2))
      (Function.update (fun _ => []) tm.k₀ ((x.take i).map (gc tm ι)).reverse)
      (Function.update (fun _ => []) tm.k₀ ((x.take (i + 1)).map (gc tm ι)).reverse) 0 0 []
      (fun k' j => by
        by_cases h : k' = tm.k₀
        · subst h
          simp only [Function.update_self, wr, Pi.zero_apply, add_zero, Option.map_some]
          rw [htake]
          exact stTape_push tm _ _ j
        · simp [wr, nop, Function.update_of_ne h])
      (fun k' => by
        by_cases h : k' = tm.k₀
        · subst h
          simp only [Function.update_self, Pi.zero_apply, add_zero]
          rw [htake]
          simp
        · simp [nop, Function.update_of_ne h])
    rw [hmove] at this
    simpa using this

/-! ### Running the machine -/

/-- The start configuration: the input reversed on the input stack. -/
private def start (x : List Bool) : tm.Cfg :=
  ⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ (x.map ι).reverse⟩

private theorem pushes_le (l : tm.Λ) :
    MetaMathlibExt.TM2Composition.pushes (tm.m l) ≤ MetaMathlibExt.TM2Composition.pushBound tm :=
  Finset.single_le_sum (f := fun l => MetaMathlibExt.TM2Composition.pushes (tm.m l))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)

private theorem run_steps (H : ℕ) (ip : Fin (x.length + 2)) :
    ∀ (T : ℕ) (l₀ : tm.Λ) (v₀ : tm.σ) (S₀ : ∀ k, List (tm.Γ k)) (vT : tm.σ)
      (ST : ∀ k, List (tm.Γ k)), Relevant tm S₀ →
      (flip bind tm.step)^[T] (some ⟨some l₀, v₀, S₀⟩) = some ⟨none, vT, ST⟩ →
      (∀ j c, (flip bind tm.step)^[j] (some ⟨some l₀, v₀, S₀⟩) = some c →
        ∀ k, (c.stk k).length + MetaMathlibExt.TM2Composition.pushBound tm ≤ H) →
      RW tm ι out H (view tm (some (.run (toQ tm (tm.m l₀)) v₀)) ip (encStk tm S₀) 0 [])
        (view tm none ip (encStk tm ST) 0 [out vT]) := by
  intro T
  induction T with
  | zero =>
    intro l₀ v₀ S₀ vT ST _ h _
    exact absurd (congrArg TM2.Cfg.l (Option.some.inj h)) (by simp)
  | succ T ih =>
    intro l₀ v₀ S₀ vT ST hrel h hb
    have hS : ∀ k, ∀ c ∈ encStk tm S₀ k, c ≤ Bm tm := by
      intro k c hc
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
      exact code_le tm k a
    have hH : ∀ k, (encStk tm S₀ k).length + MetaMathlibExt.TM2Composition.pushes (tm.m l₀) ≤ H :=
      fun k => by
        have := hb 0 _ rfl k
        have := pushes_le tm l₀
        simp only [encStk, List.length_map]
        simp only at *
        omega
    have r1 := run_stmt tm ι out H (tm.m l₀) (m_mem tm l₀) v₀ (encStk tm S₀) hS hH ip []
    obtain ⟨he, hrel'⟩ := stepAuxC_enc tm (tm.m l₀) (fun k =>
      (Set.subset_iUnion (fun l ↦ pushes tm k (tm.m l)) l₀).trans Set.subset_union_left) v₀ hrel
    rw [he] at r1
    rw [Function.iterate_succ_apply] at h
    have hstep : flip bind tm.step (some ⟨some l₀, v₀, S₀⟩) =
        some (TM2.stepAux (tm.m l₀) v₀ S₀ : tm.Cfg) := rfl
    rw [hstep] at h
    generalize (TM2.stepAux (tm.m l₀) v₀ S₀ : tm.Cfg) = c₁ at h r1 hrel' hstep
    obtain ⟨l₁, v₁, S₁⟩ := c₁
    cases l₁ with
    | none =>
      cases T with
      | zero =>
        simp only [Function.iterate_zero, id] at h
        obtain ⟨-, rfl, rfl⟩ := h
        simpa [target, enc] using r1
      | succ T =>
        have key : ∀ (c : tm.Cfg), c.l = none → ∀ n,
            (flip bind tm.step)^[n + 1] (some c) = none := by
          intro c hc n
          rw [Function.iterate_succ_apply]
          have : flip bind tm.step (some c) = none := by
            obtain ⟨l, v, S⟩ := c
            subst hc
            rfl
          rw [this]
          exact iterate_none tm n
        exact absurd ((key _ rfl T).symm.trans h) (by simp)
    | some l₁ =>
      refine r1.trans ?_
      simp only [target, enc]
      refine ih l₁ v₁ S₁ vT ST hrel' h fun j c hc => hb (j + 1) c ?_
      rw [Function.iterate_succ_apply, hstep]
      exact hc

/-! ### Space and time -/

private theorem space_of_win {St : Type} {k : ℕ} (M : MultiTapeTM k Bool St) (w : List Bool)
    (lo hi : ℤ)
    (h : ∀ s i, lo ≤ (M.runFrom (M.initCfg w) s).workTapePos i ∧
      (M.runFrom (M.initCfg w) s).workTapePos i ≤ hi) :
    M.RunsInSpace w (k * (hi + 1 - lo).toNat) := by
  intro p
  calc p.space ≤ ∑ _i : Fin k, (Finset.Icc lo hi).card :=
        MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath (S := fun _ => Finset.Icc lo hi)
          fun c hc i => by
            obtain ⟨n, rfl⟩ := RelSeries.mem_def.1 hc
            rw [MultiTapeTM.runPath_apply_eq_runFrom, p.head_eq]
            exact Finset.mem_Icc.2 (h _ i)
    _ = k * (hi + 1 - lo).toNat := by simp [Int.card_Icc]

private theorem relevant_start (x : List Bool) : Relevant tm (start tm ι x).stk := by
  intro k a ha
  by_cases hk : k = tm.k₀
  · exact Set.mem_union_right _ hk
  · simp [start, Function.update_of_ne hk] at ha

private theorem encStk_start (x : List Bool) :
    encStk tm (start tm ι x).stk =
      Function.update (fun _ => []) tm.k₀ (x.map (gc tm ι)).reverse := by
  funext k
  by_cases hk : k = tm.k₀
  · subst hk; simp [encStk, start, gc]
  · simp [encStk, start, Function.update_of_ne hk]

private theorem layer1 (f : List Bool → Bool) (H : ℕ → ℕ)
    (hrun : ∀ x, ∃ T vT ST, (flip bind tm.step)^[T] (some (start tm ι x)) = some ⟨none, vT, ST⟩ ∧
      out vT = f x)
    (hb : ∀ x j c, (flip bind tm.step)^[j] (some (start tm ι x)) = some c →
      ∀ k, (c.stk k).length ≤ H x.length) :
    Cslib.Turing.MultiTapeTM.Decides (sim tm ι out) {x | f x = true} ∧
    Cslib.Turing.MultiTapeTM.SpaceBoundedBy (sim tm ι out)
      (fun n => nT tm * (n + H n + MetaMathlibExt.TM2Composition.pushBound tm + 2)) ∧
    ∃ t, Cslib.Turing.MultiTapeTM.TimeBoundedBy (sim tm ι out) t := by
  have key : ∀ x : List Bool, ∃ t, ((sim tm ι out).runFrom ((sim tm ι out).initCfg x) t).Halted ∧
      ((sim tm ι out).runFrom ((sim tm ι out).initCfg x) t).output = [f x] ∧
      ∀ s, Win tm (x.length + H x.length + MetaMathlibExt.TM2Composition.pushBound tm)
        ((sim tm ι out).runFrom ((sim tm ι out).initCfg x) s) := by
    intro x
    obtain ⟨T, vT, ST, hT, hout⟩ := hrun x
    set Hw := x.length + H x.length + MetaMathlibExt.TM2Composition.pushBound tm
    have r1 := load_run tm ι out (x := x) Hw (by omega) x.length 0 (by omega)
    have r2 := run_steps tm ι out (x := x) Hw ⟨x.length + 1, by omega⟩ T tm.main tm.initialState
      (start tm ι x).stk vT ST (relevant_start tm ι x) hT (fun j c hc k => by
        have := hb x j c hc k; omega)
    rw [encStk_start] at r2
    simp only [List.take_zero, List.map_nil, List.reverse_nil] at r1
    have hnil : Function.update (fun _ : tm.K => ([] : List ℕ)) tm.k₀ [] = fun _ => [] :=
      Function.update_eq_self _ _
    rw [hnil] at r1
    obtain ⟨t, ht, hw⟩ := r1.trans r2
    have e : view tm (some .load) (⟨0 + 1, by omega⟩ : Fin (x.length + 2)) (fun _ => []) 0 [] =
        (sim tm ι out).initCfg x := by
      rw [init_eq]; congr 1
    rw [e] at ht hw
    refine ⟨t, by rw [ht]; rfl, by rw [ht, hout]; rfl, fun s => ?_⟩
    by_cases hs : s ≤ t
    · exact hw s hs
    · have := hw t le_rfl
      rwa [← Nat.add_sub_cancel' (le_of_not_ge hs), Turing.MultiTapeTM.runFrom_add,
        Cslib.Turing.MultiTapeTM.runFrom_of_halted (by rw [ht]; rfl)]
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · obtain ⟨t, ht, ho, -⟩ := key x
    refine ⟨t, ht, ?_⟩
    rw [ho]
    cases hf : f x <;> simp [MultiTapeTM.indicator, hf]
  · obtain ⟨t, -, -, hw⟩ := key x
    have := space_of_win (sim tm ι out) x (-1)
      ((x.length + H x.length + MetaMathlibExt.TM2Composition.pushBound tm : ℕ) : ℤ) hw
    refine this.mono (le_of_eq ?_)
    congr 1
  · classical
    have hh : ∀ x : List Bool, ∃ t, ((sim tm ι out).runFrom ((sim tm ι out).initCfg x) t).Halted :=
      fun x => (key x).imp fun _ h => h.1
    refine ⟨fun n => (List.finite_length_eq (α := Bool) n).toFinset.sup fun w => Nat.find (hh w),
      fun w => ?_⟩
    refine MultiTapeTM.runsInTime_of_halted
      (Cslib.Turing.MultiTapeTM.halted_runFrom_mono ?_ (Nat.find_spec (hh w)))
    exact Finset.le_sup (f := fun w => Nat.find (hh w)) (by simp)

end

end Simulation

/-! ### The decider as a multi-stack machine -/

section Decider

open Turing MetaMathlibExt MetaMathlibExt.TM2Program Function

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin FinTM2.kDecidableEq

private inductive Own
  | I | X | Y | N | A | C | Ad | Tm | T | W | Z
  deriving DecidableEq

private instance : Fintype Own :=
  Fintype.ofList [.I, .X, .Y, .N, .A, .C, .Ad, .Tm, .T, .W, .Z] (by intro x; cases x <;> simp)

private inductive HPh
  | hd | body | l2 | rest | emit | drain | move
  deriving DecidableEq

private instance : Fintype HPh :=
  Fintype.ofList [.hd, .body, .l2, .rest, .emit, .drain, .move] (by intro x; cases x <;> simp)

private inductive OL (n : ℕ)
  | cp | hor (i : Fin (n + 1)) (ph : HPh) | mv | lw1 | lw2 | lx0 | lx1 | lx2 | go | chk | yes
  | inc | back | ext | no
  deriving DecidableEq, Fintype

variable (V : FinTM2) (ιV : Bool → V.Γ V.k₀) (oV : V.Γ V.k₁ → Bool) (cs : List ℕ)

private abbrev KD := V.K ⊕ Own

private abbrev ΓD : KD V → Type
  | .inl k => V.Γ k
  | .inr _ => Bool

private abbrev ΛD := V.Λ ⊕ OL cs.length

private abbrev σD := V.σ × Option Bool

private instance : Flag (σD V) :=
  ⟨fun b => (V.initialState, if b then some true else none), fun v => v.2.isSome,
    fun b => by cases b <;> rfl⟩

private abbrev St := TM2.Stmt (ΓD V) (ΛD V cs) (σD V)

/-- Stack `o` as a stack of the decider. -/
private abbrev ok (o : Own) : KD V := .inr o

private def bt {o : Own} (b : Bool) : ΓD V (ok V o) := b

/-- A statement of the verifier as a statement of the decider: the verifier's stacks and labels
are embedded, and its halt becomes a jump to the answer check. -/
private def liftS : TM2.Stmt V.Γ V.Λ V.σ → St V cs
  | .push k f q => .push (.inl k) (fun v => f v.1) (liftS q)
  | .peek k f q => .peek (.inl k) (fun v o => (f v.1 o, v.2)) (liftS q)
  | .pop k f q => .pop (.inl k) (fun v o => (f v.1 o, v.2)) (liftS q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftS q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftS q₁) (liftS q₂)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .goto fun _ => .inr .chk

/-- Pop `o`, keeping the popped bit in the state. -/
private def popS (o : Own) (q : St V cs) : St V cs := .pop (ok V o) (fun v r => (v.1, r)) q

private def gotoS (l : OL cs.length) : St V cs := .goto fun _ => .inr l

private def pushS (o : Own) (f : σD V → Bool) (q : St V cs) : St V cs := .push (ok V o) f q

private def pushV (f : σD V → Bool) (q : St V cs) : St V cs :=
  .push (.inl V.k₀) (fun v => ιV (f v)) q

private def horS (i : Fin (cs.length + 1)) (ph : HPh) : St V cs :=
  if h : i.val < cs.length then
    match ph with
    | .hd => forHead (ok V .N) (ok V .Ad) (bt V true) (.inr (.hor i .body)) (.inr (.hor i .rest))
    | .body => xfer (ok V .A) [⟨ok V .C, bt V true⟩, ⟨ok V .Tm, bt V true⟩] (.inr (.hor i .body))
        (.inr (.hor i .l2))
    | .l2 => xfer (ok V .Tm) [⟨ok V .A, bt V true⟩] (.inr (.hor i .l2)) (.inr (.hor i .hd))
    | .rest => xfer (ok V .Ad) [⟨ok V .N, bt V true⟩] (.inr (.hor i .rest)) (.inr (.hor i .emit))
    | .emit => emit (ok V .C) (List.replicate cs[i.val] (bt V true)) (.inr (.hor i .drain))
    | .drain => xfer (ok V .A) [] (.inr (.hor i .drain)) (.inr (.hor i .move))
    | .move => xfer (ok V .C) [⟨ok V .A, bt V true⟩] (.inr (.hor i .move))
        (.inr (.hor ⟨i.val + 1, by omega⟩ .hd))
  else gotoS V cs .mv

private def MD : ΛD V cs → St V cs
  | .inl l => liftS V cs (V.m l)
  | .inr .cp => popS V cs .I (.branch (fun v => v.2.isSome)
      (pushS V cs .X (fun v => v.2.getD false) (pushS V cs .N (fun _ => true) (gotoS V cs .cp)))
      (gotoS V cs (.hor 0 .hd)))
  | .inr (.hor i ph) => horS V cs i ph
  | .inr .mv => xfer (ok V .A) [⟨ok V .T, bt V true⟩] (.inr .mv) (.inr .lw1)
  | .inr .lw1 => popS V cs .W (.branch (fun v => v.2.isSome)
      (pushS V cs .Z (fun v => v.2.getD false) (gotoS V cs .lw1)) (gotoS V cs .lw2))
  | .inr .lw2 => popS V cs .Z (.branch (fun v => v.2.isSome)
      (pushV V ιV cs (fun _ => false) (pushV V ιV cs (fun v => v.2.getD false)
        (pushV V ιV cs (fun _ => true) (pushS V cs .W (fun v => v.2.getD false)
          (gotoS V cs .lw2)))))
      (gotoS V cs .lx0))
  | .inr .lx0 => pushV V ιV cs (fun _ => false) (gotoS V cs .lx1)
  | .inr .lx1 => popS V cs .X (.branch (fun v => v.2.isSome)
      (pushS V cs .Y (fun v => v.2.getD false) (gotoS V cs .lx1)) (gotoS V cs .lx2))
  | .inr .lx2 => popS V cs .Y (.branch (fun v => v.2.isSome)
      (pushV V ιV cs (fun _ => false) (pushV V ιV cs (fun _ => true)
        (pushV V ιV cs (fun v => v.2.getD false) (pushV V ιV cs (fun _ => true)
          (pushV V ιV cs (fun _ => true) (pushV V ιV cs (fun _ => true)
            (pushS V cs .X (fun v => v.2.getD false) (gotoS V cs .lx2))))))))
      (gotoS V cs .go))
  | .inr .go => .load (fun v => (V.initialState, v.2)) (.goto fun _ => .inl V.main)
  | .inr .chk => .pop (.inl V.k₁) (fun v r => (v.1, r.map oV))
      (.branch (fun v => v.2 == some true) (gotoS V cs .yes) (gotoS V cs .inc))
  | .inr .yes => .load (fun v => (v.1, some true)) .halt
  | .inr .inc => popS V cs .W (.branch (fun v => v.2 == some true)
      (pushS V cs .Z (fun _ => false) (gotoS V cs .inc))
      (.branch (fun v => v.2.isSome) (pushS V cs .W (fun _ => true) (gotoS V cs .back))
        (gotoS V cs .ext)))
  | .inr .back => xfer (ok V .Z) [⟨ok V .W, bt V false⟩] (.inr .back) (.inr .lw1)
  | .inr .ext => popS V cs .T (.branch (fun v => v.2.isSome)
      (pushS V cs .W (fun _ => false) (gotoS V cs .back)) (gotoS V cs .no))
  | .inr .no => .load (fun v => (v.1, some false)) .halt

/-- The decider. -/
private def D : FinTM2 where
  K := KD V
  k₀ := ok V .I
  k₁ := ok V .I
  Γ := ΓD V
  Λ := ΛD V cs
  main := .inr .cp
  σ := σD V
  initialState := (V.initialState, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := MD V ιV oV cs

/-! ### Stacks of the decider -/

private def mkS (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) : ∀ k : KD V, List (ΓD V k)
  | .inl k => S k
  | .inr o => O o

private theorem update_mkS_inl (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (k : V.K)
    (l : List (V.Γ k)) :
    update (mkS V S O) (.inl k) l = mkS V (update S k l) O := by
  funext k'
  unfold Function.update
  cases k' with
  | inl k' =>
    by_cases h : k' = k
    · subst h; simp [mkS]
    · have h' : (Sum.inl k' : KD V) ≠ Sum.inl k := fun e => h (Sum.inl_injective e)
      simp [mkS, h, h']
  | inr o => simp [mkS]

private theorem update_mkS_inr (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (o : Own)
    (l : List Bool) :
    update (mkS V S O) (.inr o) l = mkS V S (update O o l) := by
  funext k'
  unfold Function.update
  cases k' with
  | inl k' => simp [mkS]
  | inr o' =>
    by_cases h : o' = o
    · subst h; simp [mkS]
    · have h' : (Sum.inr o' : KD V) ≠ Sum.inr o := fun e => h (Sum.inr_injective e)
      simp [mkS, h, h']

private def labOf : Option V.Λ → ΛD V cs
  | none => .inr .chk
  | some l => .inl l

private theorem stepAux_liftS (q : TM2.Stmt V.Γ V.Λ V.σ) (v : V.σ) (b : Option Bool)
    (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) :
    TM2.stepAux (liftS V cs q) (v, b) (mkS V S O) =
      ⟨some (labOf V cs (TM2.stepAux q v S).l), ((TM2.stepAux q v S).var, b),
        mkS V (TM2.stepAux q v S).stk O⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftS, TM2.stepAux]
    erw [update_mkS_inl]
    exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [liftS, TM2.stepAux]
    erw [update_mkS_inl]
    exact ih _ _
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftS, TM2.stepAux]
    cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => rfl
  | halt => rfl

private theorem run_lift : ∀ (s : ℕ) (l : V.Λ) (v : V.σ) (S : ∀ k, List (V.Γ k)) (v' : V.σ)
    (S' : ∀ k, List (V.Γ k)),
    (flip bind V.step)^[s] (some ⟨some l, v, S⟩) = some ⟨none, v', S'⟩ →
    ∀ (b : Option Bool) (O : Own → List Bool),
      Run (MD V ιV oV cs) s ⟨some (.inl l), (v, b), mkS V S O⟩
        ⟨some (.inr .chk), (v', b), mkS V S' O⟩ := by
  intro s
  induction s with
  | zero =>
    intro l v S v' S' h
    exact absurd (congrArg TM2.Cfg.l (Option.some.inj h)) (by simp)
  | succ s ih =>
    intro l v S v' S' h b O
    rw [Function.iterate_succ_apply] at h
    have hstep : flip bind V.step (some ⟨some l, v, S⟩) =
        some (TM2.stepAux (V.m l) v S : V.Cfg) := rfl
    rw [hstep] at h
    have hD : TM2.step (MD V ιV oV cs) ⟨some (.inl l), (v, b), mkS V S O⟩ =
        some ⟨some (labOf V cs (TM2.stepAux (V.m l) v S).l),
          ((TM2.stepAux (V.m l) v S).var, b), mkS V (TM2.stepAux (V.m l) v S).stk O⟩ := by
      simp only [TM2.step, MD]
      rw [stepAux_liftS]
    generalize (TM2.stepAux (V.m l) v S : V.Cfg) = c₁ at h hD
    obtain ⟨l₁, v₁, S₁⟩ := c₁
    cases l₁ with
    | none =>
      cases s with
      | zero =>
        simp only [Function.iterate_zero, id] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact Run.head hD (Run.zero _)
      | succ s =>
        have key : ∀ (c : V.Cfg), c.l = none → ∀ n,
            (flip bind V.step)^[n + 1] (some c) = none := by
          intro c hc n
          rw [Function.iterate_succ_apply]
          have : flip bind V.step (some c) = none := by
            obtain ⟨l, v, S⟩ := c
            subst hc
            rfl
          rw [this]
          exact iter_none _ n
        exact absurd ((key _ rfl s).symm.trans h) (by simp)
    | some l₁ => exact Run.head hD (ih l₁ v₁ S₁ v' S' h b O)

/-! ### Runs with bounded stacks -/

private abbrev DCfg := TM2.Cfg (ΓD V) (ΛD V cs) (σD V)

private abbrev pB : ℕ := TM2Composition.pushBound (D V ιV oV cs)

private def RunB (n : ℕ) (c d : DCfg V cs) (B : ℕ) : Prop :=
  Run (MD V ιV oV cs) n c d ∧ ∀ j ≤ n, ∀ c', (flip bind (TM2.step (MD V ιV oV cs)))^[j] (some c) =
    some c' → ∀ k, (c'.stk k).length ≤ B

private def ReachB (c d : DCfg V cs) (B : ℕ) : Prop := ∃ n, RunB V ιV oV cs n c d B

variable {V ιV oV cs}

private theorem RunB.of_run {n : ℕ} {c d : DCfg V cs} {B₀ B : ℕ} (h : Run (MD V ιV oV cs) n c d)
    (hc : ∀ k, (c.stk k).length ≤ B₀) (hB : B₀ + pB V ιV oV cs * n ≤ B) :
    RunB V ιV oV cs n c d B := by
  refine ⟨h, fun j hj c' hc' k => ?_⟩
  have h1 : (c'.stk k).length ≤ (c.stk k).length + pB V ιV oV cs * j :=
    TM2Composition.length_iter (D V ιV oV cs) k j c c' hc'
  have h2 := hc k
  have h3 := Nat.mul_le_mul_left (pB V ιV oV cs) hj
  omega

private theorem RunB.trans {n m : ℕ} {c d e : DCfg V cs} {B : ℕ} (h₁ : RunB V ιV oV cs n c d B)
    (h₂ : RunB V ιV oV cs m d e B) : RunB V ιV oV cs (n + m) c e B := by
  refine ⟨h₁.1.trans h₂.1, fun j hj c' hc' => ?_⟩
  by_cases hjn : j ≤ n
  · exact h₁.2 j hjn c' hc'
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + n := ⟨j - n, by omega⟩
    rw [Function.iterate_add_apply] at hc'
    erw [h₁.1] at hc'
    exact h₂.2 i (by omega) c' hc'

private theorem ReachB.trans {c d e : DCfg V cs} {B : ℕ} (h₁ : ReachB V ιV oV cs c d B)
    (h₂ : ReachB V ιV oV cs d e B) : ReachB V ιV oV cs c e B := by
  obtain ⟨n, h₁⟩ := h₁
  obtain ⟨m, h₂⟩ := h₂
  exact ⟨n + m, h₁.trans h₂⟩

private theorem ReachB.of_run {n : ℕ} {c d : DCfg V cs} {B₀ B : ℕ} (h : Run (MD V ιV oV cs) n c d)
    (hc : ∀ k, (c.stk k).length ≤ B₀) (hB : B₀ + pB V ιV oV cs * n ≤ B) :
    ReachB V ιV oV cs c d B :=
  ⟨n, RunB.of_run h hc hB⟩

variable (V ιV oV cs)

/-! ### Phases of the decider -/

variable {V ιV oV cs} in
private theorem Run.congr_tgt {n : ℕ} {c d e : DCfg V cs} (h : Run (MD V ιV oV cs) n c d)
    (he : d = e) :
    Run (MD V ιV oV cs) n c e := he ▸ h

variable {V ιV oV cs} in
private theorem Run.head' {n : ℕ} {c d e e' : DCfg V cs} (h₁ : TM2.step (MD V ιV oV cs) c = some d)
    (h₂ : Run (MD V ιV oV cs) n d e) (he : e = e') : Run (MD V ιV oV cs) (n + 1) c e' :=
  he ▸ Run.head h₁ h₂

private abbrev cfg (l : OL cs.length) (v : σD V) (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) :
    DCfg V cs := ⟨some (.inr l), v, mkS V S O⟩

private theorem mkS_inr (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (o : Own) :
    mkS V S O (.inr o) = O o := rfl

private theorem cp_run (S : ∀ k, List (V.Γ k)) : ∀ (r : List Bool) (O : Own → List Bool) (v : σD V),
    O .I = r →
    Run (MD V ιV oV cs) (r.length + 1) (cfg V cs .cp v S O)
      (cfg V cs (.hor 0 .hd) (v.1, none) S
        (update (update (update O .I []) .X (r.reverse ++ O .X)) .N
          (List.replicate r.length true ++ O .N))) := by
  intro r
  induction r with
  | nil =>
    intro O v hI
    refine Run.single ?_
    simp only [MD, popS, gotoS, TM2.stepAux, mkS_inr, hI, ok, update_mkS_inr, List.head?_nil,
      List.tail_nil, Option.isSome_none, Bool.cond_false]
    congr 2
    funext o; cases o <;> simp
  | cons b r ih =>
    intro O v hI
    have h1 := ih (update (update (update O .I r) .X (b :: O .X)) .N (true :: O .N))
      (v.1, some b) (by simp)
    refine Run.head' ?_ h1 ?_
    · simp only [TM2.step, MD, popS, pushS, gotoS, TM2.stepAux, mkS_inr, hI, ok, update_mkS_inr,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
      rfl
    · exact congrArg (fun O => cfg V cs (.hor 0 .hd) (v.1, none) S O) (by
        funext o; cases o <;> simp [List.replicate_succ'])

private abbrev Stk := ∀ k : KD V, List (ΓD V k)

private def loopRes (s : Own) (F : Bool → Stk V → Stk V) : List Bool → Stk V → Stk V
  | [], Sd => Sd
  | b :: r, Sd => loopRes s F r (F b (update Sd (ok V s) r))

private theorem loop_run {self next : OL cs.length} {s : Own} {q : St V cs}
    (F : Bool → Stk V → Stk V)
    (hM : MD V ιV oV cs (.inr self) =
      popS V cs s (.branch (fun v => v.2.isSome) q (gotoS V cs next)))
    (hq : ∀ (u : V.σ) (b : Bool) (Sd : Stk V),
      TM2.stepAux q (u, some b) Sd = ⟨some (.inr self), (u, some b), F b Sd⟩)
    (hF : ∀ b (Sd : Stk V), F b Sd (ok V s) = Sd (ok V s)) :
    ∀ (r : List Bool) (u : V.σ) (b₀ : Option Bool) (Sd : Stk V), Sd (ok V s) = r →
      Run (MD V ιV oV cs) (r.length + 1) ⟨some (.inr self), (u, b₀), Sd⟩
        ⟨some (.inr next), (u, none), loopRes V s F r Sd⟩ := by
  intro r
  induction r with
  | nil =>
    intro u b₀ Sd hS
    refine Run.single ?_
    have hu : update Sd (ok V s) [] = Sd := by rw [← hS]; exact update_eq_self _ _
    simp only [hM, popS, gotoS, TM2.stepAux, hS, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, hu, loopRes]
  | cons b r ih =>
    intro u b₀ Sd hS
    have h1 := ih u (some b) (F b (update Sd (ok V s) r)) (by rw [hF]; simp)
    refine Run.head ?_ h1
    simp only [TM2.step, hM, popS, TM2.stepAux, hS, List.head?_cons, List.tail_cons,
      Option.isSome_some, Bool.cond_true, hq]

/-! #### Building the verifier input -/

private def encL (l : List Bool) : List Bool := l.flatMap fun b => [true, b, false]

private def encX (l : List Bool) : List Bool :=
  l.flatMap fun b => [true, true, true, b, true, false]

private def F₁ (o : Own) (b : Bool) (Sd : Stk V) : Stk V := update Sd (ok V o) (b :: Sd (ok V o))

private theorem F₁_mkS (o : Own) (b : Bool) (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) :
    F₁ V o b (mkS V S O) = mkS V S (update O o (b :: O o)) := by
  simp only [F₁, update_mkS_inr]
  rfl

private theorem mv_closed (s o : Own) (hso : s ≠ o) (S : ∀ k, List (V.Γ k)) :
    ∀ (r : List Bool) (O : Own → List Bool), O s = r →
      loopRes V s (F₁ V o) r (mkS V S O) =
        mkS V S (update (update O s []) o (r.reverse ++ O o)) := by
  intro r
  induction r with
  | nil =>
    intro O hO
    simp only [loopRes, List.reverse_nil, List.nil_append]
    congr 1
    funext o'
    by_cases h1 : o' = s
    · subst h1; simp [hO, hso]
    · by_cases h2 : o' = o
      · subst h2; simp
      · simp [h1, h2]
  | cons b r ih =>
    intro O hO
    simp only [loopRes]
    rw [update_mkS_inr, F₁_mkS, ih _ (by simp [Function.update_apply, hso])]
    congr 1
    funext o'
    by_cases h1 : o' = s
    · subst h1; simp [Function.update_apply, hso]
    · by_cases h2 : o' = o
      · subst h2; simp [h1]
      · simp [Function.update_apply, h1, h2]

private theorem lw1_run (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (u : V.σ) (b₀ : Option Bool) :
    Run (MD V ιV oV cs) ((O .W).length + 1) (cfg V cs .lw1 (u, b₀) S O)
      (cfg V cs .lw2 (u, none) S (update (update O .W []) .Z ((O .W).reverse ++ O .Z))) := by
  have := loop_run V ιV oV cs (self := .lw1) (next := .lw2) (s := .W)
    (q := pushS V cs .Z (fun v => v.2.getD false) (gotoS V cs .lw1)) (F₁ V .Z) rfl
    (fun u b Sd => rfl) (fun b Sd => by simp [F₁]) (O .W) u b₀ (mkS V S O) rfl
  rwa [mv_closed V .W .Z (by decide) S (O .W) O rfl] at this

private theorem lx1_run (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (u : V.σ) (b₀ : Option Bool) :
    Run (MD V ιV oV cs) ((O .X).length + 1) (cfg V cs .lx1 (u, b₀) S O)
      (cfg V cs .lx2 (u, none) S (update (update O .X []) .Y ((O .X).reverse ++ O .Y))) := by
  have := loop_run V ιV oV cs (self := .lx1) (next := .lx2) (s := .X)
    (q := pushS V cs .Y (fun v => v.2.getD false) (gotoS V cs .lx1)) (F₁ V .Y) rfl
    (fun u b Sd => rfl) (fun b Sd => by simp [F₁]) (O .X) u b₀ (mkS V S O) rfl
  rwa [mv_closed V .X .Y (by decide) S (O .X) O rfl] at this

private def pv (a : Bool) (Sd : Stk V) : Stk V := update Sd (.inl V.k₀) (ιV a :: Sd (.inl V.k₀))

private theorem pv_mkS (a : Bool) (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) :
    pv V ιV a (mkS V S O) = mkS V (update S V.k₀ (ιV a :: S V.k₀)) O := by
  simp only [pv]
  erw [update_mkS_inl]
  rfl

private def F₂ (b : Bool) (Sd : Stk V) : Stk V :=
  F₁ V .W b (pv V ιV true (pv V ιV b (pv V ιV false Sd)))

private def F₄ (b : Bool) (Sd : Stk V) : Stk V :=
  F₁ V .X b (pv V ιV true (pv V ιV true (pv V ιV true (pv V ιV b (pv V ιV true
    (pv V ιV false Sd))))))

private theorem lw2_closed (S : ∀ k, List (V.Γ k)) :
    ∀ (z : List Bool) (O : Own → List Bool), O .Z = z →
      loopRes V .Z (F₂ V ιV) z (mkS V S O) =
        mkS V (update S V.k₀ ((encL z.reverse).map ιV ++ S V.k₀))
          (update (update O .Z []) .W (z.reverse ++ O .W)) := by
  intro z
  induction z generalizing S with
  | nil =>
    intro O hO
    simp only [loopRes, List.reverse_nil, encL, List.flatMap_nil, List.map_nil, List.nil_append,
      update_eq_self]
    congr 1
    funext o'; cases o' <;> simp [hO]
  | cons b z ih =>
    intro O hO
    simp only [loopRes, F₂]
    rw [update_mkS_inr, pv_mkS, pv_mkS, pv_mkS, F₁_mkS]
    simp only [update_self, update_idem]
    rw [ih _ _ (by simp)]
    simp only [update_self, update_idem]
    congr 1
    · congr 1
      simp [encL]
    · funext o'; cases o' <;> simp

private theorem lw2_run (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (u : V.σ) (b₀ : Option Bool) :
    Run (MD V ιV oV cs) ((O .Z).length + 1) (cfg V cs .lw2 (u, b₀) S O)
      (cfg V cs .lx0 (u, none) (update S V.k₀ ((encL (O .Z).reverse).map ιV ++ S V.k₀))
        (update (update O .Z []) .W ((O .Z).reverse ++ O .W))) := by
  have := loop_run V ιV oV cs (self := .lw2) (next := .lx0) (s := .Z)
    (q := pushV V ιV cs (fun _ => false) (pushV V ιV cs (fun v => v.2.getD false)
        (pushV V ιV cs (fun _ => true) (pushS V cs .W (fun v => v.2.getD false)
          (gotoS V cs .lw2))))) (F₂ V ιV) rfl
    (fun u b Sd => rfl) (fun b Sd => by simp [F₂, F₁, pv]) (O .Z) u b₀ (mkS V S O) rfl
  rwa [lw2_closed V ιV S (O .Z) O rfl] at this

private theorem lx2_closed (S : ∀ k, List (V.Γ k)) :
    ∀ (y : List Bool) (O : Own → List Bool), O .Y = y →
      loopRes V .Y (F₄ V ιV) y (mkS V S O) =
        mkS V (update S V.k₀ ((encX y.reverse).map ιV ++ S V.k₀))
          (update (update O .Y []) .X (y.reverse ++ O .X)) := by
  intro y
  induction y generalizing S with
  | nil =>
    intro O hO
    simp only [loopRes, List.reverse_nil, encX, List.flatMap_nil, List.map_nil, List.nil_append,
      update_eq_self]
    congr 1
    funext o'; cases o' <;> simp [hO]
  | cons b y ih =>
    intro O hO
    simp only [loopRes, F₄]
    rw [update_mkS_inr, pv_mkS, pv_mkS, pv_mkS, pv_mkS, pv_mkS, pv_mkS, F₁_mkS]
    simp only [update_self, update_idem]
    rw [ih _ _ (by simp)]
    simp only [update_self, update_idem]
    congr 1
    · congr 1
      simp [encX]
    · funext o'; cases o' <;> simp

private theorem lx2_run (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (u : V.σ) (b₀ : Option Bool) :
    Run (MD V ιV oV cs) ((O .Y).length + 1) (cfg V cs .lx2 (u, b₀) S O)
      (cfg V cs .go (u, none) (update S V.k₀ ((encX (O .Y).reverse).map ιV ++ S V.k₀))
        (update (update O .Y []) .X ((O .Y).reverse ++ O .X))) := by
  have := loop_run V ιV oV cs (self := .lx2) (next := .go) (s := .Y)
    (q := pushV V ιV cs (fun _ => false) (pushV V ιV cs (fun _ => true)
        (pushV V ιV cs (fun v => v.2.getD false) (pushV V ιV cs (fun _ => true)
          (pushV V ιV cs (fun _ => true) (pushV V ιV cs (fun _ => true)
            (pushS V cs .X (fun v => v.2.getD false) (gotoS V cs .lx2))))))))
    (F₄ V ιV) rfl
    (fun u b Sd => rfl) (fun b Sd => by simp [F₄, F₁, pv]) (O .Y) u b₀ (mkS V S O) rfl
  rwa [lx2_closed V ιV S (O .Y) O rfl] at this

private theorem lx0_run (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (v : σD V) :
    Run (MD V ιV oV cs) 1 (cfg V cs .lx0 v S O)
      (cfg V cs .lx1 v (update S V.k₀ (ιV false :: S V.k₀)) O) := by
  refine Run.single ?_
  have := pv_mkS V ιV false S O
  simp only [pv] at this
  simp only [MD, pushV, gotoS, TM2.stepAux, cfg]
  rw [this]

private theorem go_run (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (v : σD V) :
    Run (MD V ιV oV cs) 1 (cfg V cs .go v S O)
      ⟨some (.inl V.main), (V.initialState, v.2), mkS V S O⟩ :=
  Run.single rfl

/-! #### Transfers on the decider's own stacks -/

private theorem addU_one_mkS (o : Own) (b : Bool) (m : ℕ) (S : ∀ k, List (V.Γ k))
    (O : Own → List Bool) :
    addU [⟨ok V o, bt V b⟩] m (mkS V S O) = mkS V S (update O o (List.replicate m b ++ O o)) := by
  funext k
  cases k with
  | inl k => exact addU_single_ne _ _ _ Sum.inl_ne_inr
  | inr o' =>
    by_cases h : o' = o
    · subst h
      rw [addU_single_self]
      simp [mkS, bt]
    · rw [addU_single_ne _ _ _ (fun e => h (Sum.inr_injective e))]
      simp [mkS, h]

private theorem addU_nil_mkS (m : ℕ) (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) :
    addU ([] : List (Σ k, ΓD V k)) m (mkS V S O) = mkS V S O := by
  funext k; simp [addU]

private theorem xfer_mkS {self next : OL cs.length} {s o : Own} (hso : s ≠ o) (b u : Bool)
    (hM : MD V ιV oV cs (.inr self) = xfer (ok V s) [⟨ok V o, bt V b⟩] (.inr self) (.inr next))
    (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (m : ℕ) (hO : O s = List.replicate m u)
    (v : σD V) :
    Run (MD V ιV oV cs) (m + 1) (cfg V cs self v S O)
      (cfg V cs next (Flag.tag false) S
        (update (update O s []) o (List.replicate m b ++ O o))) := by
  have := xfer_run (M := MD V ιV oV cs) hM (single_nodupKeys _)
    (by simpa using hso) (bt V u) m v (mkS V S O) hO
  rw [update_mkS_inr, addU_one_mkS] at this
  convert this using 4
  simp [Ne.symm hso]

private theorem drain_mkS {self next : OL cs.length} {s : Own} (u : Bool)
    (hM : MD V ιV oV cs (.inr self) = xfer (ok V s) [] (.inr self) (.inr next))
    (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (m : ℕ) (hO : O s = List.replicate m u)
    (v : σD V) :
    Run (MD V ιV oV cs) (m + 1) (cfg V cs self v S O)
      (cfg V cs next (Flag.tag false) S (update O s [])) := by
  have := xfer_run (M := MD V ιV oV cs) hM List.nodupKeys_nil (by simp) (bt V u) m v (mkS V S O) hO
  rwa [update_mkS_inr, addU_nil_mkS] at this

private theorem mv_run (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (m : ℕ)
    (hO : O .A = List.replicate m true) (v : σD V) :
    Run (MD V ιV oV cs) (m + 1) (cfg V cs .mv v S O)
      (cfg V cs .lw1 (Flag.tag false) S (update (update O .A []) .T
        (List.replicate m true ++ O .T))) :=
  xfer_mkS V ιV oV cs (by decide) true true rfl S O m hO v

private theorem back_run (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (m : ℕ)
    (hO : O .Z = List.replicate m false) (v : σD V) :
    Run (MD V ιV oV cs) (m + 1) (cfg V cs .back v S O)
      (cfg V cs .lw1 (Flag.tag false) S (update (update O .Z []) .W
        (List.replicate m false ++ O .W))) :=
  xfer_mkS V ιV oV cs (by decide) false false rfl S O m hO v

/-! #### Checking the answer and moving to the next witness -/

private theorem chk_run (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (u : V.σ) (b : Option Bool)
    (a : V.Γ V.k₁) (hS : S V.k₁ = [a]) :
    Run (MD V ιV oV cs) 1 (cfg V cs .chk (u, b) S O)
      (cfg V cs (cond (oV a) .yes .inc) (u, some (oV a)) (update S V.k₁ []) O) := by
  refine Run.single ?_
  have e : mkS V S O (.inl V.k₁) = [a] := hS
  simp only [MD, gotoS, TM2.stepAux, e, List.head?_cons, List.tail_cons, Option.map_some]
  erw [update_mkS_inl]
  cases oV a <;> rfl

private theorem yes_run (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (v : σD V) :
    Run (MD V ιV oV cs) 1 (cfg V cs .yes v S O) ⟨none, (v.1, some true), mkS V S O⟩ :=
  Run.single rfl

private theorem no_run (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (v : σD V) :
    Run (MD V ιV oV cs) 1 (cfg V cs .no v S O) ⟨none, (v.1, some false), mkS V S O⟩ :=
  Run.single rfl

private theorem ext_run_some (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (v : σD V) (a : Bool)
    (t : List Bool) (hO : O .T = a :: t) :
    Run (MD V ιV oV cs) 1 (cfg V cs .ext v S O)
      (cfg V cs .back (v.1, some a) S (update (update O .T t) .W (false :: O .W))) := by
  refine Run.single ?_
  simp only [MD, popS, pushS, gotoS, TM2.stepAux, mkS_inr, hO, ok, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, update_mkS_inr]
  simp

private theorem ext_run_none (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (v : σD V)
    (hO : O .T = []) :
    Run (MD V ιV oV cs) 1 (cfg V cs .ext v S O) (cfg V cs .no (v.1, none) S O) := by
  refine Run.single ?_
  have hu : update O .T [] = O := by rw [← hO]; exact update_eq_self _ _
  simp only [MD, popS, gotoS, TM2.stepAux, mkS_inr, hO, ok, List.head?_nil,
    List.tail_nil, Option.isSome_none, Bool.cond_false, update_mkS_inr, hu]

private theorem inc_run_f (S : ∀ k, List (V.Γ k)) (r : List Bool) :
    ∀ (k : ℕ) (O : Own → List Bool) (v : σD V), O .W = List.replicate k true ++ false :: r →
      Run (MD V ιV oV cs) (k + 1) (cfg V cs .inc v S O)
        (cfg V cs .back (v.1, some false) S
          (update (update O .W (true :: r)) .Z (List.replicate k false ++ O .Z))) := by
  intro k
  induction k with
  | zero =>
    intro O v hO
    refine Run.single ?_
    simp only [List.replicate_zero, List.nil_append] at hO
    simp only [MD, popS, pushS, gotoS, TM2.stepAux, mkS_inr, hO, ok, List.head?_cons,
      List.tail_cons, Option.isSome_some, update_mkS_inr]
    rw [show (some false == some true) = false from rfl]
    simp only [Bool.cond_false, Bool.cond_true, cfg]
    congr 2
    funext o; cases o <;> simp
  | succ k ih =>
    intro O v hO
    have h1 := ih (update (update O .W (List.replicate k true ++ false :: r)) .Z (false :: O .Z))
      (v.1, some true) (by simp)
    refine Run.head' ?_ h1 ?_
    · simp only [List.replicate_succ, List.cons_append] at hO
      simp only [TM2.step, MD, popS, pushS, gotoS, TM2.stepAux, mkS_inr, hO, ok, List.head?_cons,
        List.tail_cons, update_mkS_inr]
      simp
    · exact congrArg (fun O => cfg V cs .back (v.1, some false) S O) (by
        funext o; cases o <;> simp [List.replicate_succ'])

private theorem inc_run_e (S : ∀ k, List (V.Γ k)) :
    ∀ (k : ℕ) (O : Own → List Bool) (v : σD V), O .W = List.replicate k true →
      Run (MD V ιV oV cs) (k + 1) (cfg V cs .inc v S O)
        (cfg V cs .ext (v.1, none) S
          (update (update O .W []) .Z (List.replicate k false ++ O .Z))) := by
  intro k
  induction k with
  | zero =>
    intro O v hO
    refine Run.single ?_
    simp only [List.replicate_zero] at hO
    simp only [MD, popS, pushS, gotoS, TM2.stepAux, mkS_inr, hO, ok, List.head?_nil,
      List.tail_nil, update_mkS_inr]
    simp only [Option.isSome_none, Bool.cond_false, cfg]
    have hu : update O .W [] = O := by rw [← hO]; exact update_eq_self _ _
    simp only [List.replicate_zero, List.nil_append, hu, update_eq_self]
    rfl
  | succ k ih =>
    intro O v hO
    have h1 := ih (update (update O .W (List.replicate k true)) .Z (false :: O .Z))
      (v.1, some true) (by simp)
    refine Run.head' ?_ h1 ?_
    · simp only [List.replicate_succ] at hO
      simp only [TM2.step, MD, popS, pushS, gotoS, TM2.stepAux, mkS_inr, hO, ok, List.head?_cons,
        List.tail_cons, update_mkS_inr]
      simp
    · exact congrArg (fun O => cfg V cs .ext (v.1, none) S O) (by
        funext o; cases o <;> simp [List.replicate_succ'])

/-! #### Horner's rule on unary counters -/

private theorem hor_step (S : ∀ k, List (V.Γ k)) (i : ℕ) (hi : i < cs.length) (O : Own → List Bool)
    (v : σD V) (nn acc : ℕ) (hN : O .N = List.replicate nn true)
    (hA : O .A = List.replicate acc true) (hAd : O .Ad = []) (hC : O .C = []) (hT : O .Tm = []) :
    Run (MD V ιV oV cs)
      ((nn * (2 * acc + 3) + nn + 2) + 1 + (acc + 1) + ((nn * acc + cs[i]) + 1))
      (cfg V cs (.hor ⟨i, by omega⟩ .hd) v S O)
      (cfg V cs (.hor ⟨i + 1, by omega⟩ .hd) (Flag.tag false) S
        (update O .A (List.replicate (nn * acc + cs[i]) true))) := by
  have r1 := mul_run (M := MD V ιV oV cs) (a := ok V .N) (ad := ok V .Ad) (b := ok V .A)
    (c := ok V .C) (t := ok V .Tm) (ua := bt V true) (uad := bt V true) (ub := bt V true)
    (uc := bt V true) (ut := bt V true) (head := .inr (.hor ⟨i, by omega⟩ .hd))
    (body := .inr (.hor ⟨i, by omega⟩ .body)) (l₂ := .inr (.hor ⟨i, by omega⟩ .l2))
    (rest := .inr (.hor ⟨i, by omega⟩ .rest)) (next := .inr (.hor ⟨i, by omega⟩ .emit))
    (by simp [MD, horS, hi]) (by simp [MD, horS, hi]) (by simp [MD, horS, hi])
    (by simp [MD, horS, hi]) (by simp [ok]) nn acc 0 v (mkS V S O) hN hAd hA hC hT
  rw [update_mkS_inr] at r1
  have r2 := emit_run (M := MD V ιV oV cs) (self := .inr (.hor ⟨i, by omega⟩ .emit))
    (next := .inr (.hor ⟨i, by omega⟩ .drain)) (k := ok V .C)
    (xs := List.replicate cs[i] (bt V (o := .C) true)) (by simp [MD, horS, hi]) (Flag.tag false)
    (mkS V S (update O .C (List.replicate (nn * acc + 0) true)))
  rw [update_mkS_inr] at r2
  have key := ((r1.trans r2).trans (drain_mkS V ιV oV cs (self := .hor ⟨i, by omega⟩ .drain)
    (next := .hor ⟨i, by omega⟩ .move) (s := .A) true (by simp [MD, horS, hi]) S _ acc ?_
    (Flag.tag false))).trans (xfer_mkS V ιV oV cs (self := .hor ⟨i, by omega⟩ .move)
    (next := .hor ⟨i + 1, by omega⟩ .hd) (s := .C) (o := .A) (by decide) true true
    (by simp [MD, horS, hi]) S _ (nn * acc + cs[i]) ?_ (Flag.tag false))
  · refine Run.congr_tgt key (congrArg (cfg V cs _ _ S) (funext fun o => ?_))
    cases o <;> simp [hC, mkS]
  · simp [hA]
  · simp [bt, List.replicate_append_replicate, Nat.add_comm, mkS]

private theorem hor_last (S : ∀ k, List (V.Γ k)) (O : Own → List Bool) (v : σD V) (ph : HPh) :
    Run (MD V ιV oV cs) 1 (cfg V cs (.hor ⟨cs.length, by omega⟩ ph) v S O)
      (cfg V cs .mv v S O) :=
  Run.single (by simp [MD, horS, gotoS, TM2.stepAux])

/-! ### Enumerating the witnesses -/

/-- Successor in the bijective base-two numeration, least significant digit first. -/
private def incList : List Bool → List Bool
  | [] => [false]
  | false :: t => true :: t
  | true :: t => false :: incList t

/-- Value in the bijective base-two numeration (`false` is the digit one, `true` the digit two). -/
private def val : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 2 else 1) + 2 * val t

private theorem val_incList (w : List Bool) : val (incList w) = val w + 1 := by
  induction w with
  | nil => rfl
  | cons b t ih => cases b <;> simp [incList, val, ih] <;> omega

private theorem val_injective : Function.Injective val := by
  intro w
  induction w with
  | nil =>
    intro w' h
    cases w' with
    | nil => rfl
    | cons b t => cases b <;> simp [val] at h <;> omega
  | cons b t ih =>
    intro w' h
    cases w' with
    | nil => cases b <;> simp [val] at h
    | cons b' t' =>
      have h' : (if b then 2 else 1) + 2 * val t = (if b' then 2 else 1) + 2 * val t' := h
      cases b <;> cases b' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h'
      · rw [ih (a₂ := t') (by omega)]
      · omega
      · omega
      · rw [ih (a₂ := t') (by omega)]

private theorem val_add_two_le (w : List Bool) : val w + 2 ≤ 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [val]
  | cons b t ih =>
    simp only [val, List.length_cons, pow_succ] at ih ⊢
    split_ifs <;> omega

private theorem val_replicate_true (k : ℕ) : val (List.replicate k true) + 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp [val]
  | succ k ih =>
    simp only [List.replicate_succ, val, ite_true, pow_succ] at ih ⊢
    omega

private theorem incList_f (k : ℕ) (r : List Bool) :
    incList (List.replicate k true ++ false :: r) = List.replicate k false ++ true :: r := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, incList, ih]

private theorem incList_e (k : ℕ) :
    incList (List.replicate k true) = List.replicate k false ++ [false] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, incList, ih]

private theorem decomp (w : List Bool) :
    (∃ k r, w = List.replicate k true ++ false :: r) ∨ ∃ k, w = List.replicate k true := by
  induction w with
  | nil => exact Or.inr ⟨0, rfl⟩
  | cons b t ih =>
    cases b with
    | false => exact Or.inl ⟨0, t, rfl⟩
    | true =>
      rcases ih with ⟨k, r, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inl ⟨k + 1, r, rfl⟩
      · exact Or.inr ⟨k + 1, rfl⟩

/-! ### The verifier input -/

open MetaMathlibExt.BitstringEncoding in
private theorem enc_pair (x w : List Bool) :
    bitEncode (x, w) = encX x ++ false :: encL w := by
  have hL : ∀ l : List Bool, bitEncode l = encL l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      change ((b :: l).map bitEncode |>.map delimit).flatten = _
      change ((l.map bitEncode).map delimit).flatten = _ at ih
      simp only [List.map_cons, List.flatten_cons, ih, encL, List.flatMap_cons]
      rfl
  have hD : ∀ l : List Bool, delimit (encL l) = encX l ++ [false] := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [encL, encX, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
      simp only [delimit, ih]
  change delimit (bitEncode x) ++ bitEncode w = _
  rw [hL, hL, hD]
  simp

/-! ### One witness -/

/-- Own stacks at the start of the witness loop. -/
private def Oit (x w : List Bool) (nn t : ℕ) : Own → List Bool
  | .X => x
  | .N => List.replicate nn true
  | .T => List.replicate t true
  | .W => w
  | _ => []

private def S₀ : ∀ k, List (V.Γ k) := fun _ => []

open MetaMathlibExt.BitstringEncoding in
private theorem build_run (x w : List Bool) (nn t : ℕ) (v : σD V) :
    Run (MD V ιV oV cs) (2 * w.length + 2 * x.length + 6) (cfg V cs .lw1 v (S₀ V) (Oit x w nn t))
      ⟨some (.inl V.main), (V.initialState, none),
        mkS V (update (S₀ V) V.k₀ ((bitEncode (x, w)).map ιV)) (Oit x w nn t)⟩ := by
  have r1 := lw1_run V ιV oV cs (S₀ V) (Oit x w nn t) v.1 v.2
  have r2 := lw2_run V ιV oV cs (S₀ V) (update (update (Oit x w nn t) .W []) .Z
    ((Oit x w nn t .W).reverse ++ Oit x w nn t .Z)) v.1 none
  have := ((((r1.trans r2).trans (lx0_run V ιV oV cs _ _ _)).trans
    (lx1_run V ιV oV cs _ _ v.1 none)).trans (lx2_run V ιV oV cs _ _ v.1 none)).trans
    (go_run V ιV oV cs _ _ _)
  refine (Run.congr_tgt this ?_).of_eq ?_
  · simp only [Oit, Function.update_apply]
    congr 2
    · funext k
      by_cases hk : k = V.k₀
      · subst hk; simp [enc_pair, S₀]
      · simp [S₀, hk]
    · funext o; cases o <;> simp [Oit]
  · simp [Oit]; omega

private theorem le_B {B₀ Cst B n : ℕ} (hB : B₀ + pB V ιV oV cs * Cst ≤ B) (hn : n ≤ Cst) :
    B₀ + pB V ιV oV cs * n ≤ B :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _).trans hB

private theorem bnd_mkS {B₀ : ℕ} (S : ∀ k, List (V.Γ k)) (O : Own → List Bool)
    (hS : ∀ k, (S k).length ≤ B₀) (hO : ∀ o, (O o).length ≤ B₀) :
    ∀ k, (mkS V S O k).length ≤ B₀ := by
  intro k; cases k with
  | inl k => exact hS k
  | inr o => exact hO o

private theorem bnd_Oit {B₀ : ℕ} (x w : List Bool) (nn t : ℕ) (h1 : x.length ≤ B₀) (h2 : nn ≤ B₀)
    (h3 : t ≤ B₀) (h4 : w.length ≤ B₀) : ∀ o, (Oit x w nn t o).length ≤ B₀ := by
  intro o; cases o <;> simp [Oit] <;> omega

private theorem bnd_S₀ {B₀ : ℕ} : ∀ k, (S₀ V k).length ≤ B₀ := fun _ => by simp [S₀]

open MetaMathlibExt.BitstringEncoding in
private theorem toChk (x w : List Bool) (nn t : ℕ) (v : σD V) (l : List (V.Γ V.k₁))
    (s : ℕ) (hs : (flip bind V.step)^[s] (some (initList V ((bitEncode (x, w)).map ιV))) =
      some (haltList V l))
    {B₀ Cst B : ℕ} (hB : B₀ + pB V ιV oV cs * Cst ≤ B)
    (h1 : (bitEncode (x, w)).length ≤ B₀) (h2 : w.length ≤ B₀) (h3 : t ≤ B₀)
    (h4 : x.length ≤ B₀) (h5 : nn ≤ B₀)
    (c1 : 2 * w.length + 2 * x.length + 6 ≤ Cst) (c2 : s ≤ Cst) :
    ReachB V ιV oV cs (cfg V cs .lw1 v (S₀ V) (Oit x w nn t))
      (cfg V cs .chk (V.initialState, none) (haltList V l).stk (Oit x w nn t)) B := by
  have hO := bnd_Oit x w nn t h4 h5 h3 h2
  refine ReachB.trans (ReachB.of_run (build_run V ιV oV cs x w nn t v)
    (bnd_mkS V _ _ (bnd_S₀ V) hO) (le_B V ιV oV cs hB c1))
    (ReachB.of_run ?_ ?_ (le_B V ιV oV cs hB c2))
  · have := run_lift V ιV oV cs s V.main V.initialState (initList V ((bitEncode (x, w)).map ιV)).stk
      V.initialState (haltList V l).stk hs none (Oit x w nn t)
    rwa [← TM2Composition.update_nil_eq_initList] at this
  · refine bnd_mkS V _ _ (fun k => ?_) hO
    by_cases hk : k = V.k₀
    · subst hk; simpa [S₀] using h1
    · simp [S₀, hk]

private theorem chk_yes (x w : List Bool) (nn t : ℕ) (a : V.Γ V.k₁) (ha : oV a = true)
    {B₀ Cst B : ℕ} (hB : B₀ + pB V ιV oV cs * Cst ≤ B) (h0 : 1 ≤ B₀) (h2 : w.length ≤ B₀)
    (h3 : t ≤ B₀) (h4 : x.length ≤ B₀) (h5 : nn ≤ B₀) (c1 : 2 ≤ Cst) :
    ∃ u S', ReachB V ιV oV cs (cfg V cs .chk (V.initialState, none) (haltList V [a]).stk
      (Oit x w nn t)) ⟨none, (u, some true), S'⟩ B := by
  have r1 := chk_run V ιV oV cs (haltList V [a]).stk (Oit x w nn t) V.initialState none a
    (TM2Composition.haltList_stk_self V [a])
  rw [ha] at r1
  refine ⟨_, _, ReachB.of_run (r1.trans (yes_run V ιV oV cs _ _ _)) (bnd_mkS V _ _ (fun k => ?_)
    (bnd_Oit x w nn t h4 h5 h3 h2)) (le_B V ιV oV cs hB c1)⟩
  by_cases hk : k = V.k₁
  · subst hk; simp [TM2Composition.haltList_stk_self]; omega
  · simp [haltList, hk]

private theorem bnd_halt {B₀ : ℕ} (a : V.Γ V.k₁) (h0 : 1 ≤ B₀) :
    ∀ k, ((haltList V [a]).stk k).length ≤ B₀ := by
  intro k
  by_cases hk : k = V.k₁
  · subst hk; simp [TM2Composition.haltList_stk_self]; omega
  · simp [haltList, hk]

private theorem chk_r1 (O : Own → List Bool) (a : V.Γ V.k₁) (ha : oV a = false) :
    Run (MD V ιV oV cs) 1 (cfg V cs .chk (V.initialState, none) (haltList V [a]).stk O)
      (cfg V cs .inc (V.initialState, some false) (S₀ V) O) := by
  have r1 := chk_run V ιV oV cs (haltList V [a]).stk O V.initialState none a
    (TM2Composition.haltList_stk_self V [a])
  rw [ha, TM2Composition.update_haltList_stk] at r1
  exact r1

private theorem chk_f (x w : List Bool) (nn t : ℕ) (a : V.Γ V.k₁) (ha : oV a = false) (k : ℕ)
    (r : List Bool) (hw : w = List.replicate k true ++ false :: r)
    {B₀ Cst B : ℕ} (hB : B₀ + pB V ιV oV cs * Cst ≤ B) (h0 : 1 ≤ B₀) (h2 : w.length ≤ B₀)
    (h3 : t ≤ B₀) (h4 : x.length ≤ B₀) (h5 : nn ≤ B₀) (c1 : 2 * w.length + 4 ≤ Cst) :
    ReachB V ιV oV cs (cfg V cs .chk (V.initialState, none) (haltList V [a]).stk
      (Oit x w nn t)) (cfg V cs .lw1 (Flag.tag false) (S₀ V) (Oit x (incList w) nn t)) B := by
  have r2 := inc_run_f V ιV oV cs (S₀ V) r k (Oit x w nn t) (V.initialState, some false) hw
  have r3 := back_run V ιV oV cs (S₀ V) (update (update (Oit x w nn t) .W (true :: r)) .Z
    (List.replicate k false ++ Oit x w nn t .Z)) k (by simp [Oit]) (V.initialState, some false)
  refine ReachB.of_run (Run.congr_tgt ((chk_r1 V ιV oV cs _ a ha).trans (r2.trans r3)) ?_)
    (bnd_mkS V _ _ (bnd_halt V a h0) (bnd_Oit x w nn t h4 h5 h3 h2))
    (le_B V ιV oV cs hB (by subst hw; simp at c1 ⊢; omega))
  congr 1
  funext o; cases o <;> simp [Oit, hw, incList_f]

private theorem chk_e1 (x w : List Bool) (nn t : ℕ) (a : V.Γ V.k₁) (ha : oV a = false) (k : ℕ)
    (hw : w = List.replicate k true)
    {B₀ Cst B : ℕ} (hB : B₀ + pB V ιV oV cs * Cst ≤ B) (h0 : 1 ≤ B₀) (h2 : w.length ≤ B₀)
    (h3 : t + 1 ≤ B₀) (h4 : x.length ≤ B₀) (h5 : nn ≤ B₀) (c1 : 2 * w.length + 4 ≤ Cst) :
    ReachB V ιV oV cs (cfg V cs .chk (V.initialState, none) (haltList V [a]).stk
      (Oit x w nn (t + 1))) (cfg V cs .lw1 (Flag.tag false) (S₀ V) (Oit x (incList w) nn t)) B := by
  have r2 := inc_run_e V ιV oV cs (S₀ V) k (Oit x w nn (t + 1)) (V.initialState, some false) hw
  have r3 := ext_run_some V ιV oV cs (S₀ V) (update (update (Oit x w nn (t + 1)) .W []) .Z
    (List.replicate k false ++ Oit x w nn (t + 1) .Z)) (V.initialState, none) true
    (List.replicate t true) (by simp [Oit, List.replicate_succ])
  have r4 := back_run V ιV oV cs (S₀ V) (update (update (update (update (Oit x w nn (t + 1))
    .W []) .Z (List.replicate k false ++ Oit x w nn (t + 1) .Z)) .T (List.replicate t true)) .W
    (false :: (update (update (Oit x w nn (t + 1)) .W []) .Z
      (List.replicate k false ++ Oit x w nn (t + 1) .Z)) .W)) k (by simp [Oit])
    (V.initialState, some true)
  refine ReachB.of_run
    (Run.congr_tgt ((chk_r1 V ιV oV cs _ a ha).trans ((r2.trans r3).trans r4)) ?_)
    (bnd_mkS V _ _ (bnd_halt V a h0) (bnd_Oit x w nn (t + 1) h4 h5 h3 h2))
    (le_B V ιV oV cs hB (by subst hw; simp at c1 ⊢; omega))
  congr 1
  funext o; cases o <;> simp [Oit, hw, incList_e]

private theorem chk_e0 (x w : List Bool) (nn : ℕ) (a : V.Γ V.k₁) (ha : oV a = false) (k : ℕ)
    (hw : w = List.replicate k true)
    {B₀ Cst B : ℕ} (hB : B₀ + pB V ιV oV cs * Cst ≤ B) (h0 : 1 ≤ B₀) (h2 : w.length ≤ B₀)
    (h4 : x.length ≤ B₀) (h5 : nn ≤ B₀) (c1 : 2 * w.length + 4 ≤ Cst) :
    ∃ u S', ReachB V ιV oV cs (cfg V cs .chk (V.initialState, none) (haltList V [a]).stk
      (Oit x w nn 0)) ⟨none, (u, some false), S'⟩ B := by
  have r2 := inc_run_e V ιV oV cs (S₀ V) k (Oit x w nn 0) (V.initialState, some false) hw
  have r3 := ext_run_none V ιV oV cs (S₀ V) (update (update (Oit x w nn 0) .W []) .Z
    (List.replicate k false ++ Oit x w nn 0 .Z)) (V.initialState, none) (by simp [Oit])
  refine ⟨_, _, ReachB.of_run
    ((chk_r1 V ιV oV cs _ a ha).trans ((r2.trans r3).trans (no_run V ιV oV cs _ _ _)))
    (bnd_mkS V _ _ (bnd_halt V a h0) (bnd_Oit x w nn 0 h4 h5 (Nat.zero_le _) h2))
    (le_B V ιV oV cs hB (by subst hw; simp at c1 ⊢; omega))⟩

/-! ### The witness loop -/

open MetaMathlibExt.BitstringEncoding in
private theorem wloop_run (x : List Bool) (nn P : ℕ) (R : List Bool × List Bool → Bool)
    (oI : Bool → V.Γ V.k₁) (hoV : ∀ b, oV (oI b) = b) (Tv : ℕ → ℕ)
    (hrunV : ∀ w : List Bool, ∃ s, s ≤ Tv (bitEncode (x, w)).length ∧
      (flip bind V.step)^[s] (some (initList V ((bitEncode (x, w)).map ιV))) =
        some (haltList V [oI (R (x, w))]))
    {B₀ Cst B : ℕ} (hB : B₀ + pB V ιV oV cs * Cst ≤ B)
    (hEnc : ∀ w : List Bool, w.length ≤ P →
      (bitEncode (x, w)).length ≤ B₀ ∧ Tv (bitEncode (x, w)).length ≤ Cst)
    (hP : P + 1 ≤ B₀) (hx : x.length ≤ B₀) (hn : nn ≤ B₀)
    (hC : 2 * P + 2 * x.length + 6 ≤ Cst) :
    ∀ m (w : List Bool) (t : ℕ), val w + m = 2 ^ (P + 1) → w.length + t = P → ∀ v,
      ∃ u S' ans, ReachB V ιV oV cs (cfg V cs .lw1 v (S₀ V) (Oit x w nn t))
        ⟨none, (u, some ans), S'⟩ B ∧
        (ans = true ↔ ∃ w', val w ≤ val w' ∧ w'.length ≤ P ∧ R (x, w') = true) := by
  intro m
  induction m with
  | zero =>
    intro w t hm hl v
    have := val_add_two_le w
    have : 2 ^ (w.length + 1) ≤ 2 ^ (P + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  | succ m ih =>
    intro w t hm hl v
    obtain ⟨s, hs, hrun⟩ := hrunV w
    obtain ⟨e1, e2⟩ := hEnc w (by omega)
    have r1 := toChk V ιV oV cs x w nn t v _ s hrun hB e1 (by omega) (by omega) hx
      hn (by omega) (by omega)
    cases hR : R (x, w) with
    | true =>
      rw [hR] at r1
      obtain ⟨u, S', r2⟩ := chk_yes V ιV oV cs x w nn t (oI true) (hoV true) hB (by omega)
        (by omega) (by omega) hx hn (by omega)
      exact ⟨u, S', true, r1.trans r2, by simpa using ⟨w, le_rfl, by omega, hR⟩⟩
    | false =>
      rw [hR] at r1
      have step : ∀ t', (incList w).length + t' = P →
          ReachB V ιV oV cs (cfg V cs .lw1 v (S₀ V) (Oit x w nn t))
            (cfg V cs .lw1 (Flag.tag false) (S₀ V) (Oit x (incList w) nn t')) B →
          ∃ u S' ans, ReachB V ιV oV cs (cfg V cs .lw1 v (S₀ V) (Oit x w nn t))
            ⟨none, (u, some ans), S'⟩ B ∧
            (ans = true ↔ ∃ w', val w ≤ val w' ∧ w'.length ≤ P ∧ R (x, w') = true) := by
        intro t' hl' r2
        obtain ⟨u, S', ans, r3, hans⟩ := ih (incList w) t' (by rw [val_incList]; omega) hl'
          (Flag.tag false)
        refine ⟨u, S', ans, r2.trans r3, hans.trans ⟨fun ⟨w', h1, h2, h3⟩ =>
          ⟨w', by rw [val_incList] at h1; omega, h2, h3⟩, fun ⟨w', h1, h2, h3⟩ =>
          ⟨w', ?_, h2, h3⟩⟩⟩
        rw [val_incList]
        rcases Nat.lt_or_eq_of_le h1 with h | h
        · omega
        · rw [val_injective h] at hR; simp [hR] at h3
      rcases decomp w with ⟨k, r, hw⟩ | ⟨k, hw⟩
      · refine step t ?_ (r1.trans (chk_f V ιV oV cs x w nn t (oI false) (hoV false) k r hw hB
          (by omega) (by omega) (by omega) hx hn (by omega)))
        rw [hw, incList_f]; rw [hw] at hl; simpa using hl
      · cases t with
        | succ t =>
          refine step t ?_ (r1.trans (chk_e1 V ιV oV cs x w nn t (oI false) (hoV false) k hw hB
            (by omega) (by omega) (by omega) hx hn (by omega)))
          rw [hw, incList_e]; rw [hw] at hl; simp at hl ⊢; omega
        | zero =>
          obtain ⟨u, S', r2⟩ := chk_e0 V ιV oV cs x w nn (oI false) (hoV false) k hw hB
            (by omega) (by omega) hx hn (by omega)
          refine ⟨u, S', false, r1.trans r2, ?_⟩
          simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro w' h1 h2 h3
          have hk : k = P := by rw [hw] at hl; simpa using hl
          subst hk
          have e3 := val_replicate_true k
          have e4 := val_add_two_le w'
          have : 2 ^ (w'.length + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [← hw] at e3
          have : val w' = val w := by omega
          rw [val_injective this, hR] at h3
          exact Bool.false_ne_true h3

/-! ### Computing the witness length bound -/

open Cslib.Complexity.CookLevin.Precompute in
private theorem hornVal_take_succ (nn i : ℕ) (hi : i < cs.length) :
    hornVal (cs.take (i + 1)) nn 0 = nn * hornVal (cs.take i) nn 0 + cs[i] := by
  simp only [hornVal, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  ring

open Cslib.Complexity.CookLevin.Precompute in
private theorem hornVal_take_le (nn : ℕ) :
    ∀ i ≤ cs.length, hornVal (cs.take i) nn 0 ≤ cs.sum * (nn + 1) ^ i := by
  intro i
  induction i with
  | zero => intro _; simp [hornVal]
  | succ i ih =>
    intro hi
    rw [hornVal_take_succ cs nn i (by omega)]
    have h1 := ih (by omega)
    have h2 : cs[i] ≤ cs.sum := List.le_sum_of_mem (List.getElem_mem _)
    have h3 : 1 ≤ (nn + 1) ^ i := Nat.one_le_pow _ _ (by omega)
    have h4 : nn * hornVal (cs.take i) nn 0 ≤ nn * (cs.sum * (nn + 1) ^ i) :=
      Nat.mul_le_mul_left _ h1
    have h5 : cs.sum ≤ cs.sum * (nn + 1) ^ i := Nat.le_mul_of_pos_right _ h3
    calc nn * hornVal (cs.take i) nn 0 + cs[i] ≤
        nn * (cs.sum * (nn + 1) ^ i) + cs.sum * (nn + 1) ^ i := by
          omega
      _ = cs.sum * (nn + 1) ^ (i + 1) := by ring

open Cslib.Complexity.CookLevin.Precompute in
private theorem horner_loop (x : List Bool) (nn : ℕ) {B₀ Cst B : ℕ}
    (hB : B₀ + pB V ιV oV cs * Cst ≤ B)
    (hPm : cs.sum * (nn + 1) ^ cs.length + nn + 1 ≤ B₀) (hx : x.length ≤ B₀)
    (hC : (nn + 1) * (3 * (cs.sum * (nn + 1) ^ cs.length) + cs.sum + 8) ≤ Cst) :
    ∀ j i (hij : i + j = cs.length) (v : σD V), ∃ v',
      ReachB V ιV oV cs
        (cfg V cs (.hor ⟨i, by omega⟩ .hd) v (S₀ V)
          (update (update (update (fun _ => []) .X x) .N (List.replicate nn true)) .A
            (List.replicate (hornVal (cs.take i) nn 0) true)))
        (cfg V cs .mv v' (S₀ V)
          (update (update (update (fun _ => []) .X x) .N (List.replicate nn true)) .A
            (List.replicate (hornVal cs nn 0) true))) B := by
  intro j
  have hPm' := hornVal_take_le cs nn
  have hpow : ∀ i ≤ cs.length, (nn + 1) ^ i ≤ (nn + 1) ^ cs.length := fun i hi =>
    Nat.pow_le_pow_right (by omega) hi
  have hbnd : ∀ i ≤ cs.length, ∀ k, (mkS V (S₀ V)
      (update (update (update (fun _ => []) .X x) .N (List.replicate nn true)) .A
        (List.replicate (hornVal (cs.take i) nn 0) true)) k).length ≤ B₀ := by
    intro i hi
    have := hPm' i hi
    have := Nat.mul_le_mul_left cs.sum (hpow i hi)
    refine bnd_mkS V _ _ (bnd_S₀ V) fun o => ?_
    cases o <;> simp <;> omega
  induction j with
  | zero =>
    intro i hij v
    simp only [Nat.add_zero] at hij
    subst hij
    have h := hbnd cs.length le_rfl
    rw [List.take_length] at h ⊢
    refine ⟨v, ReachB.of_run (hor_last V ιV oV cs _ _ v .hd) h (le_B V ιV oV cs hB ?_)⟩
    have : 3 * (cs.sum * (nn + 1) ^ cs.length) + cs.sum + 8 ≤
        (nn + 1) * (3 * (cs.sum * (nn + 1) ^ cs.length) + cs.sum + 8) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  | succ j ih =>
    intro i hij v
    have hi : i < cs.length := by omega
    have r1 := hor_step V ιV oV cs (S₀ V) i hi
      (update (update (update (fun _ => []) .X x) .N (List.replicate nn true)) .A
        (List.replicate (hornVal (cs.take i) nn 0) true)) v nn (hornVal (cs.take i) nn 0)
      (by simp) (by simp) (by simp)
      (by simp) (by simp)
    rw [Function.update_idem, ← hornVal_take_succ cs nn i hi] at r1
    obtain ⟨v', r2⟩ := ih (i + 1) (by omega) (Flag.tag false)
    refine ⟨v', ReachB.trans (ReachB.of_run r1 (hbnd i hi.le) (le_B V ιV oV cs hB ?_)) r2⟩
    rw [hornVal_take_succ cs nn i hi]
    have h1 := hPm' i hi.le
    have h2 := Nat.mul_le_mul_left cs.sum (hpow i hi.le)
    have h3 : cs[i] ≤ cs.sum := List.le_sum_of_mem (List.getElem_mem _)
    have h4 : nn * hornVal (cs.take i) nn 0 ≤ nn * (cs.sum * (nn + 1) ^ cs.length) :=
      Nat.mul_le_mul_left _ (h1.trans h2)
    generalize cs.sum * (nn + 1) ^ cs.length = Pm at *
    generalize hornVal (cs.take i) nn 0 = acc at *
    have e1 : (nn + 1) * (3 * Pm + cs.sum + 8) =
        3 * (nn * Pm) + nn * cs.sum + 8 * nn + 3 * Pm + cs.sum + 8 := by ring
    have e2 : nn * (2 * acc + 3) = 2 * (nn * acc) + 3 * nn := by ring
    omega

/-! ### The whole run -/

private def Pmf (nn : ℕ) : ℕ := cs.sum * (nn + 1) ^ cs.length

private def Ef (nn : ℕ) : ℕ := 6 * nn + 1 + 3 * Pmf cs nn

private def B₀f (nn : ℕ) : ℕ := Ef cs nn + Pmf cs nn + nn + 2

private def Cstf (Tv : ℕ → ℕ) (nn : ℕ) : ℕ :=
  (nn + 1) * (3 * Pmf cs nn + cs.sum + 8) + Tv (Ef cs nn) + 2 * Pmf cs nn + 2 * nn + 10

private def Bf (Tv : ℕ → ℕ) (nn : ℕ) : ℕ := B₀f cs nn + pB V ιV oV cs * Cstf cs Tv nn

open MetaMathlibExt.BitstringEncoding in
private theorem length_enc (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 1 + 3 * w.length := by
  have hX : ∀ l : List Bool, (encX l).length = 6 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [encX, List.flatMap_cons, List.length_append] at ih ⊢
      simp [ih]
      ring
  have hL : ∀ l : List Bool, (encL l).length = 3 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [encL, List.flatMap_cons, List.length_append] at ih ⊢
      simp [ih]
      ring
  rw [enc_pair, List.length_append, List.length_cons, hX, hL]
  ring

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.CookLevin.Precompute in
private theorem full_run (x : List Bool) (R : List Bool × List Bool → Bool)
    (oI : Bool → V.Γ V.k₁) (hoV : ∀ b, oV (oI b) = b) (Tv : ℕ → ℕ) (hTv : Monotone Tv)
    (hrunV : ∀ w : List Bool, ∃ s, s ≤ Tv (bitEncode (x, w)).length ∧
      (flip bind V.step)^[s] (some (initList V ((bitEncode (x, w)).map ιV))) =
        some (haltList V [oI (R (x, w))])) :
    ∃ u S' ans, ReachB V ιV oV cs
      (cfg V cs .cp (V.initialState, none) (S₀ V) (update (fun _ => []) .I x.reverse))
      ⟨none, (u, some ans), S'⟩ (Bf V ιV oV cs Tv x.length) ∧
      (ans = true ↔ ∃ w : List Bool, w.length ≤ hornVal cs x.length 0 ∧ R (x, w) = true) := by
  set nn := x.length
  set P := hornVal cs nn 0
  have hP : P ≤ Pmf cs nn := by
    have := hornVal_take_le cs nn cs.length le_rfl
    rwa [List.take_length] at this
  have hB : B₀f cs nn + pB V ιV oV cs * Cstf cs Tv nn ≤ Bf V ιV oV cs Tv nn := le_rfl
  have hc1 : (nn + 1) * (3 * Pmf cs nn + cs.sum + 8) ≤ Cstf cs Tv nn := by
    unfold Cstf; omega
  have hc2 : 1 ≤ (nn + 1) * (3 * Pmf cs nn + cs.sum + 8) := by
    have : 3 * Pmf cs nn + cs.sum + 8 ≤ (nn + 1) * (3 * Pmf cs nn + cs.sum + 8) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- copying the input
  have r1 := cp_run V ιV oV cs (S₀ V) x.reverse (update (fun _ => []) .I x.reverse)
    (V.initialState, none) (by simp)
  have e0 : (0 : Fin (cs.length + 1)) = ⟨0, by omega⟩ := rfl
  rw [e0] at r1
  have e1 : update (update (update (update (fun _ => []) Own.I x.reverse) .I []) .X
      (x.reverse.reverse ++ update (fun _ => []) Own.I x.reverse .X)) .N
      (List.replicate x.reverse.length true ++ update (fun _ => []) Own.I x.reverse .N) =
      update (update (update (fun _ => []) .X x) .N (List.replicate nn true)) .A
        (List.replicate (hornVal (cs.take 0) nn 0) true) := by
    funext o; cases o <;> simp [hornVal, nn]
  rw [e1] at r1
  have R1 : ReachB V ιV oV cs _ _ (Bf V ιV oV cs Tv nn) := ReachB.of_run r1
    (B₀ := B₀f cs nn) (bnd_mkS V _ _ (bnd_S₀ V) fun o => by
      cases o
      all_goals simp [B₀f, nn]
      omega)
    (le_B V ιV oV cs hB (by rw [List.length_reverse]; unfold Cstf; omega))
  -- Horner's rule
  obtain ⟨v', R2⟩ := horner_loop V ιV oV cs x nn hB (by unfold B₀f Ef Pmf; omega)
    (by unfold B₀f; omega) (by unfold Pmf at hc1; exact hc1) cs.length 0 (by omega)
    (V.initialState, none)
  -- the length budget
  have r3 := mv_run V ιV oV cs (S₀ V) (update (update (update (fun _ : Own => ([] : List Bool))
    .X x) .N (List.replicate nn true)) .A (List.replicate P true)) P (by simp) v'
  have e3 : update (update (update (update (update (fun _ : Own => ([] : List Bool)) .X x) .N
      (List.replicate nn true)) .A (List.replicate P true)) .A []) .T
      (List.replicate P true ++ update (update (update (fun _ : Own => ([] : List Bool)) .X x) .N
        (List.replicate nn true)) .A (List.replicate P true) .T) = Oit x [] nn P := by
    funext o; cases o <;> simp [Oit]
  rw [e3] at r3
  have R3 : ReachB V ιV oV cs _ _ (Bf V ιV oV cs Tv nn) := ReachB.of_run r3
    (B₀ := B₀f cs nn) (bnd_mkS V _ _ (bnd_S₀ V) fun o => by
      cases o <;> simp [B₀f, Ef] <;> omega)
    (le_B V ιV oV cs hB (by unfold Cstf; omega))
  -- the witness loop
  obtain ⟨u, S', ans, R4, hans⟩ := wloop_run V ιV oV cs x nn P R oI hoV Tv hrunV hB
    (fun w hw => by
      rw [length_enc]
      refine ⟨by unfold B₀f Ef; omega, ?_⟩
      have := hTv (show 6 * x.length + 1 + 3 * w.length ≤ Ef cs nn by unfold Ef; omega)
      unfold Cstf; omega)
    (by unfold B₀f Ef; omega) (by unfold B₀f; omega) (by unfold B₀f; omega)
    (by unfold Cstf; omega) (2 ^ (P + 1)) [] P (by simp [val]) (by simp) (Flag.tag false)
  refine ⟨u, S', ans, R1.trans (R2.trans (R3.trans R4)), hans.trans ?_⟩
  exact ⟨fun ⟨w, _, h2, h3⟩ => ⟨w, h2, h3⟩, fun ⟨w, h2, h3⟩ => ⟨w, Nat.zero_le _, h2, h3⟩⟩

end

end Decider

/-! ### Polynomial bounds and the inclusion -/

section Inclusion

open Turing MetaMathlibExt MetaMathlibExt.TM2Program Function

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin FinTM2.kDecidableEq

private theorem poly_bound (Q : Polynomial ℕ) (n : ℕ) :
    Q.eval n ≤ Q.eval 1 * n ^ Q.natDegree + Q.eval 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := TM2Composition.eval_mono Q (Nat.zero_le 1)
    omega
  · have h : Q.eval n ≤ Q.eval 1 * n ^ Q.natDegree := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      simp only [one_pow, mul_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by simp at hi; omega))
    omega

variable (V : FinTM2) (ιV : Bool → V.Γ V.k₀) (oV : V.Γ V.k₁ → Bool) (cs : List ℕ)

/-- The space bound of the decider, as a polynomial. -/
private def Bpoly (T : Polynomial ℕ) : Polynomial ℕ :=
  let Pm := Polynomial.C cs.sum * (Polynomial.X + 1) ^ cs.length
  let E := Polynomial.C 6 * Polynomial.X + 1 + Polynomial.C 3 * Pm
  (E + Pm + Polynomial.X + 2) + Polynomial.C (pB V ιV oV cs) *
    ((Polynomial.X + 1) * (Polynomial.C 3 * Pm + Polynomial.C cs.sum + 8) + T.comp E +
      Polynomial.C 2 * Pm + Polynomial.C 2 * Polynomial.X + 10)

private theorem Bpoly_eval (T : Polynomial ℕ) (n : ℕ) :
    (Bpoly V ιV oV cs T).eval n = Bf V ιV oV cs (fun m => T.eval m) n := by
  simp only [Bpoly, Bf, B₀f, Cstf, Ef, Pmf, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_comp, Polynomial.eval_ofNat]

private theorem start_eq (x : List Bool) :
    (start (D V ιV oV cs) id x : DCfg V cs) =
      cfg V cs .cp (V.initialState, none) (S₀ V) (update (fun _ => []) .I x.reverse) := by
  simp only [start, cfg]
  congr 1
  funext k
  cases k with
  | inl k => rfl
  | inr o =>
    by_cases h : o = .I
    · subst h; simp [mkS, D]
    · simp [mkS, h, D]

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.CookLevin.Precompute in
private theorem decider_spec (R : List Bool × List Bool → Bool) (oI : Bool → V.Γ V.k₁)
    (hoV : ∀ b, oV (oI b) = b) (T : Polynomial ℕ)
    (hrunV : ∀ x w : List Bool, ∃ s, s ≤ T.eval (bitEncode (x, w)).length ∧
      (flip bind V.step)^[s] (some (initList V ((bitEncode (x, w)).map ιV))) =
        some (haltList V [oI (R (x, w))]))
    (x : List Bool) :
    (∃ Tn vT ST, (flip bind (D V ιV oV cs).step)^[Tn] (some (start (D V ιV oV cs) id x)) =
        some ⟨none, vT, ST⟩ ∧
      ((vT.2 == some true) = true ↔ ∃ w : List Bool, w.length ≤ hornVal cs x.length 0 ∧
        R (x, w) = true)) ∧
    (∀ j c, (flip bind (D V ιV oV cs).step)^[j] (some (start (D V ιV oV cs) id x)) =
        some c → ∀ k, (c.stk k).length ≤ (Bpoly V ιV oV cs T).eval x.length) := by
  obtain ⟨u, S', ans, ⟨N, hRun, hBd⟩, hans⟩ := full_run V ιV oV cs x R oI hoV
    (fun m => T.eval m) (fun _ _ h => TM2Composition.eval_mono T h) (hrunV x)
  have hs := start_eq V ιV oV cs x
  refine ⟨⟨N, (u, some ans), S', ?_, ?_⟩, fun j c hc k => ?_⟩
  · rw [hs]; exact hRun
  · rw [← hans]; cases ans <;> simp
  · rw [Bpoly_eval]
    rw [hs] at hc
    by_cases hj : j ≤ N
    · exact hBd j hj c hc k
    · exfalso
      obtain ⟨i, rfl⟩ : ∃ i, j = (i + 1) + N := ⟨j - N - 1, by omega⟩
      rw [Function.iterate_add_apply] at hc
      erw [hRun] at hc
      have key : ∀ (c : (D V ιV oV cs).Cfg), c.l = none → ∀ n,
          (flip bind (D V ιV oV cs).step)^[n + 1] (some c) = none := by
        intro c hc n
        rw [Function.iterate_succ_apply]
        have : flip bind (D V ιV oV cs).step (some c) = none := by
          obtain ⟨l, v, S⟩ := c
          subst hc
          rfl
        rw [this]
        exact iter_none _ n
      exact absurd ((key _ rfl i).symm.trans hc) (by simp)

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
  Cslib.Complexity.CookLevin.Precompute in
private theorem np_subset_pspace_aux : MetaMathlibExt.ComplexityTheory.NP ⊆ PSPACE := by
  intro L hL
  obtain ⟨p, R, ⟨hV⟩, hLR⟩ := hL
  let V := hV.tm
  let ιV : Bool → V.Γ V.k₀ := hV.inputAlphabet.invFun
  let oV : V.Γ V.k₁ → Bool := hV.outputAlphabet
  let oI : Bool → V.Γ V.k₁ := hV.outputAlphabet.invFun
  let cs := coeffs p
  have hoV : ∀ b, oV (oI b) = b := fun b => hV.outputAlphabet.apply_symm_apply b
  have hrunV : ∀ x w : List Bool, ∃ s, s ≤ hV.time.eval (bitEncode (x, w)).length ∧
      (flip bind V.step)^[s] (some (initList V ((bitEncode (x, w)).map ιV))) =
        some (haltList V [oI (R (x, w))]) :=
    fun x w => ⟨(hV.outputsFun (x, w)).steps, (hV.outputsFun (x, w)).steps_le_m,
      (hV.outputsFun (x, w)).evals_in_steps⟩
  have spec := decider_spec V ιV oV cs R oI hoV hV.time hrunV
  obtain ⟨hdec, hsp, htime⟩ := layer1 (D V ιV oV cs) id (fun v => v.2 == some true)
    (fun x => L x) (fun n => (Bpoly V ιV oV cs hV.time).eval n)
    (fun x => by
      obtain ⟨Tn, vT, ST, h1, h2⟩ := (spec x).1
      refine ⟨Tn, vT, ST, h1, ?_⟩
      rw [hornVal_coeffs] at h2
      exact Bool.eq_iff_iff.2 (h2.trans (hLR x).symm))
    (fun x => (spec x).2)
  let Q : Polynomial ℕ := Polynomial.C (nT (D V ιV oV cs)) * (Polynomial.X +
    Bpoly V ιV oV cs hV.time + Polynomial.C (TM2Composition.pushBound (D V ιV oV cs)) + 2)
  have hQ : ∀ n, nT (D V ιV oV cs) * (n + (Bpoly V ιV oV cs hV.time).eval n +
      TM2Composition.pushBound (D V ιV oV cs) + 2) = Q.eval n := by
    intro n
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat]
  change langOf L ∈ Cslib.Turing.MultiTapeTM.Classes.PSPACE
  refine Set.mem_iUnion.2 ⟨Q.natDegree, Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.2
    ⟨Q.eval 1, Q.eval 1, _, _, inferInstance, sim (D V ιV oV cs) id (fun v => v.2 == some true),
      hdec, hsp.mono fun n => ?_, htime⟩⟩
  rw [hQ]
  exact poly_bound Q n

end

end Inclusion

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **NP is contained in PSPACE.** Every decision problem in NP also belongs to PSPACE, the class
of decision problems decidable in polynomial space.

Source: S. Arora and B. Barak, Computational Complexity: A
Modern Approach, Cambridge University Press, 2009, Theorem 4.14 (NP ⊆ PSPACE); C. H.
Papadimitriou, Computational Complexity, Addison-Wesley, 1994, Theorem 7.2. -/
public theorem np_subset_pspace :
    MetaMathlibExt.ComplexityTheory.NP ⊆ PSPACE :=
  np_subset_pspace_aux

end MetaMathlibExt.Complexity.KeyTheorems.NPSubsetPSPACE
