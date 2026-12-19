/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextSensitive.LBA
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.Basic

/-!
# Every context-sensitive grammar has a linear bounded automaton

This module proves `Cslib.CSGToLBAWanted.csg_implies_lba`: for every
context-sensitive grammar `g` over a finite terminal alphabet `Γ` there are a
finite tape alphabet `Sigma`, an injective input embedding `Γ → Sigma`, and a
nondeterministic linear bounded automaton over `Sigma` whose language, read
back through the embedding, is exactly the language of `g`.

The automaton is the reverse-derivation machine. Its tape holds a sentential
form of `g` with blank cells interspersed: the form is the list of non-blank
cells. Starting from the input word, the machine repeatedly

* walks to some cell, guesses a production `l → r`, then scans right,
  skipping blanks, matching the symbols of `r` in order and overwriting them
  with the symbols of `l` followed by blanks (possible since `|l| ≤ |r|`);

and finally walks to the left end and checks, scanning right up to the right
end, that the form is the start symbol alone. Every step keeps the tape
inside the input cells.

Soundness is an invariant: in the idle state the tape's form derives the
input word, and in the middle of a match the partially rewritten form is one
production away from a form that derives it. Completeness replays a
derivation backwards, one production at a time.

## References

* M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage,
  2013, §5.1.
* J. E. Hopcroft, R. Motwani, J. D. Ullman, *Introduction to Automata Theory,
  Languages, and Computation*, 3rd ed., Pearson, 2007, §11.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CSGToLBAWanted

open Cslib.Language

universe u

/-! ### States -/

/-- The states of the reverse-derivation machine: roaming, matching the
right side of production `k` at position `i`, checking the final form (before
and after seeing the start symbol), and accepting. -/
private inductive St (n m : ℕ) : Type u
  | idle : St n m
  | app (k : Fin n) (i : Fin m) : St n m
  | chk0 : St n m
  | chk1 : St n m
  | acc : St n m

private instance instFiniteSt (n m : ℕ) : Finite (St.{u} n m) :=
  Finite.of_injective (β := (Fin n × Fin m) ⊕ Fin 4)
    (fun q => match q with
      | .idle => .inr 0
      | .app k i => .inl (k, i)
      | .chk0 => .inr 1
      | .chk1 => .inr 2
      | .acc => .inr 3)
    (by intro a b h; cases a <;> cases b <;> simp_all)

private instance instFiniteMove : Finite LBAMove :=
  Finite.of_injective (β := Fin 3)
    (fun mv => match mv with
      | .left => 0
      | .stay => 1
      | .right => 2)
    (by intro a b h; cases a <;> cases b <;> simp_all)

/-- A bound on the right-side lengths of the productions. -/
private def bnd {Γ N : Type*} (g : CSGrammar Γ N) : ℕ :=
  (g.rules.map fun r => r.2.length).sum + 1

private theorem bnd_pos {Γ N : Type*} (g : CSGrammar Γ N) : 0 < bnd g :=
  Nat.succ_pos _

private theorem len_le_sum {α β : Type*} :
    ∀ (rs : List (α × List β)) (r : α × List β), r ∈ rs →
      r.2.length ≤ (rs.map fun r => r.2.length).sum
  | [], _, h => by simp at h
  | r' :: rs, r, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [List.map_cons, List.sum_cons]
      omega
    · have := len_le_sum rs r h
      simp only [List.map_cons, List.sum_cons]
      omega

/-! ### Boundary tags -/

private theorem ofHead_end {h n : ℕ}
    (hb : LBABoundary.ofHead h n = .right ∨ LBABoundary.ofHead h n = .both) : h + 1 = n := by
  revert hb
  unfold LBABoundary.ofHead
  split_ifs <;> simp <;> omega

private theorem ofHead_start {h n : ℕ}
    (hb : LBABoundary.ofHead h n = .left ∨ LBABoundary.ofHead h n = .both) : h = 0 := by
  revert hb
  unfold LBABoundary.ofHead
  split_ifs <;> simp <;> omega

private theorem ofHead_end_mk {h n : ℕ} (hn : h + 1 = n) :
    LBABoundary.ofHead h n = .right ∨ LBABoundary.ofHead h n = .both := by
  unfold LBABoundary.ofHead
  split_ifs <;> simp_all

private theorem ofHead_zero (n : ℕ) :
    LBABoundary.ofHead 0 n = .left ∨ LBABoundary.ofHead 0 n = .both := by
  by_cases hn : n = 1
  · right
    simp [LBABoundary.ofHead, hn]
  · left
    simp [LBABoundary.ofHead, hn]

/-! ### Steps of an arbitrary linear bounded automaton -/

private theorem join_mid {S : Type*} (L R : List (Option S)) (x : Option S) :
    ((L ++ x :: R)[L.length]?).join = x := by
  rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

private theorem step_mk {Q S : Type*} {M : LinearBoundedAutomaton Q S} {q q' : Q}
    {L R : List (Option S)} {x y : Option S} {mv : LBAMove}
    (h : (q', y, mv) ∈ M.delta q x (LBABoundary.ofHead L.length (L.length + R.length + 1)))
    (hl : mv.legal L.length (L.length + R.length + 1)) :
    M.Step ⟨q, L ++ x :: R, L.length⟩ ⟨q', L ++ y :: R, mv.moveHead L.length⟩ := by
  refine ⟨q', y, mv, ?_, ?_, ?_⟩
  · have e : (L ++ x :: R).length = L.length + R.length + 1 := by simp; omega
    rw [join_mid, e]
    exact h
  · simp
  · have e : (L ++ x :: R).length = L.length + R.length + 1 := by simp; omega
    simpa [e] using hl

private theorem step_keep {Q S : Type*} {M : LinearBoundedAutomaton Q S} {q q' : Q}
    {t : List (Option S)} {h : ℕ} {mv : LBAMove} (hh : h < t.length)
    (hd : (q', t[h], mv) ∈ M.delta q t[h] (LBABoundary.ofHead h t.length))
    (hl : mv.legal h t.length) :
    M.Step ⟨q, t, h⟩ ⟨q', t, mv.moveHead h⟩ :=
  ⟨q', t[h], mv, by simpa [List.getElem?_eq_getElem hh] using hd, by simp, hl⟩

private theorem step_inv {Q S : Type*} {M : LinearBoundedAutomaton Q S}
    {c c' : LBAConfig Q S} (h : M.Step c c') :
    ∃ L x R q' y mv, c.tape = L ++ x :: R ∧ c.head = L.length ∧
      (q', y, mv) ∈ M.delta c.state x
        (LBABoundary.ofHead L.length (L.length + R.length + 1)) ∧
      c' = ⟨q', L ++ y :: R, mv.moveHead L.length⟩ ∧
      mv.legal L.length (L.length + R.length + 1) := by
  obtain ⟨st, t, hd0⟩ := c
  obtain ⟨q', y, mv, hd, rfl, hl⟩ := h
  have hlt : hd0 < t.length := by
    cases mv <;> simp only [LBAMove.legal] at hl <;> omega
  obtain ⟨L, x, R, rfl, rfl⟩ : ∃ L x R, t = L ++ x :: R ∧ hd0 = L.length :=
    ⟨t.take hd0, t[hd0], t.drop (hd0 + 1),
      by rw [List.getElem_cons_drop, List.take_append_drop], by simp; omega⟩
  have e : (L ++ x :: R).length = L.length + R.length + 1 := by simp; omega
  refine ⟨L, x, R, q', y, mv, rfl, rfl, ?_, ?_, ?_⟩
  · rw [join_mid, e] at hd
    exact hd
  · simp
  · simpa [e] using hl

/-! ### The machine -/

section Construction

variable {Γ N Sigma : Type*} (g : CSGrammar Γ N) (val : Sigma → Symbol Γ N)

/-- The transition relation of the reverse-derivation machine; `val` reads a
tape symbol as a grammar symbol. -/
private inductive Tr : St.{u} g.rules.length (bnd g) → Option Sigma → LBABoundary →
    St.{u} g.rules.length (bnd g) × Option Sigma × LBAMove → Prop
  | idleL (x : Option Sigma) (b : LBABoundary) : Tr .idle x b (.idle, x, .left)
  | idleR (x : Option Sigma) (b : LBABoundary) : Tr .idle x b (.idle, x, .right)
  | begin (x : Option Sigma) (b : LBABoundary) (k : Fin g.rules.length) :
      Tr .idle x b (.app k ⟨0, bnd_pos g⟩, x, .stay)
  | startChk (x : Option Sigma) (b : LBABoundary) (hb : b = .left ∨ b = .both) :
      Tr .idle x b (.chk0, x, .stay)
  | skip (k : Fin g.rules.length) (i : Fin (bnd g)) (b : LBABoundary) :
      Tr (.app k i) none b (.app k i, none, .right)
  | matchMid (k : Fin g.rules.length) (i i' : Fin (bnd g)) (s : Sigma) (y : Option Sigma)
      (b : LBABoundary) (h1 : g.rules[k].2[(i : ℕ)]? = some (val s))
      (h2 : (i' : ℕ) = i + 1) (h3 : y.map val = g.rules[k].1[(i : ℕ)]?) :
      Tr (.app k i) (some s) b (.app k i', y, .right)
  | matchEnd (k : Fin g.rules.length) (i : Fin (bnd g)) (s : Sigma) (y : Option Sigma)
      (b : LBABoundary) (h1 : g.rules[k].2[(i : ℕ)]? = some (val s))
      (h2 : (i : ℕ) + 1 = g.rules[k].2.length) (h3 : y.map val = g.rules[k].1[(i : ℕ)]?) :
      Tr (.app k i) (some s) b (.idle, y, .stay)
  | chk0Blank (b : LBABoundary) : Tr .chk0 none b (.chk0, none, .right)
  | chk0S (s : Sigma) (b : LBABoundary) (hs : val s = .nonterminal g.initial) :
      Tr .chk0 (some s) b (.chk1, some s, .right)
  | chk0Acc (s : Sigma) (b : LBABoundary) (hs : val s = .nonterminal g.initial)
      (hb : b = .right ∨ b = .both) : Tr .chk0 (some s) b (.acc, some s, .stay)
  | chk1Blank (b : LBABoundary) : Tr .chk1 none b (.chk1, none, .right)
  | chk1Acc (b : LBABoundary) (hb : b = .right ∨ b = .both) :
      Tr .chk1 none b (.acc, none, .stay)

/-- The reverse-derivation machine. -/
private noncomputable def mach [Finite Sigma] :
    LinearBoundedAutomaton (St.{u} g.rules.length (bnd g)) Sigma where
  q₀ := .idle
  qAcc := .acc
  delta q x b := (Set.toFinite {y | Tr g val q x b y}).toFinset

private theorem mem_delta [Finite Sigma] {q : St.{u} g.rules.length (bnd g)} {x : Option Sigma}
    {b : LBABoundary} {y : St.{u} g.rules.length (bnd g) × Option Sigma × LBAMove} :
    y ∈ (mach g val).delta q x b ↔ Tr g val q x b y :=
  Set.Finite.mem_toFinset _

/-! ### Forms of tapes -/

/-- The sentential form on a tape: its non-blank cells, read through `val`. -/
private def fm (t : List (Option Sigma)) : List (Symbol Γ N) :=
  t.filterMap (Option.map val)

private theorem fm_nil : fm val [] = [] := rfl

private theorem fm_cons_none (R : List (Option Sigma)) : fm val (none :: R) = fm val R := rfl

private theorem fm_cons_some (s : Sigma) (R : List (Option Sigma)) :
    fm val (some s :: R) = val s :: fm val R := rfl

private theorem fm_cons (y : Option Sigma) (R : List (Option Sigma)) :
    fm val (y :: R) = (y.map val).toList ++ fm val R := by
  cases y <;> rfl

private theorem fm_append (L R : List (Option Sigma)) :
    fm val (L ++ R) = fm val L ++ fm val R :=
  List.filterMap_append

private theorem fm_init (emb : Γ → Sigma) (hemb : ∀ a, val (emb a) = Symbol.terminal a)
    (w : List Γ) : fm val ((w.map emb).map some) = w.map Symbol.terminal := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, fm_cons_some, hemb, ih]

/-! ### Soundness -/

/-- The invariant of a state on a tape split at the head into `L` and `R`. -/
private def J (w : List Γ) :
    St.{u} g.rules.length (bnd g) → List (Option Sigma) → List (Option Sigma) → Prop
  | .idle, L, R => Derives g (fm val L ++ fm val R) (w.map Symbol.terminal)
  | .app k i, L, R => ∃ P, fm val L = P ++ g.rules[k].1.take i ∧
      Derives g (P ++ g.rules[k].2.take i ++ fm val R) (w.map Symbol.terminal)
  | .chk0, L, R => fm val L = [] ∧ Derives g (fm val L ++ fm val R) (w.map Symbol.terminal)
  | .chk1, L, R => fm val L = [Symbol.nonterminal g.initial] ∧
      Derives g (fm val L ++ fm val R) (w.map Symbol.terminal)
  | .acc, _, _ => Derives g [Symbol.nonterminal g.initial] (w.map Symbol.terminal)

/-- The invariant of a configuration. -/
private def Inv (w : List Γ) (c : LBAConfig (St.{u} g.rules.length (bnd g)) Sigma) : Prop :=
  ∃ L R, c.tape = L ++ R ∧ c.head = L.length ∧ J g val w c.state L R

private theorem inv_idle {w : List Γ} {t : List (Option Sigma)} {h : ℕ}
    (hD : Derives g (fm val t) (w.map Symbol.terminal)) (hh : h ≤ t.length) :
    Inv.{u} g val w ⟨.idle, t, h⟩ := by
  refine ⟨t.take h, t.drop h, (List.take_append_drop h t).symm, by simp [hh], ?_⟩
  change Derives g (fm val (t.take h) ++ fm val (t.drop h)) _
  rw [← fm_append, List.take_append_drop]
  exact hD

private theorem inv_step [Finite Sigma] (hcs : IsContextSensitive g) {w : List Γ}
    {c c' : LBAConfig (St.{u} g.rules.length (bnd g)) Sigma}
    (hc : Inv g val w c) (h : (mach g val).Step c c') : Inv g val w c' := by
  obtain ⟨st, t, hd0⟩ := c
  obtain ⟨L, x, R, q', y, mv, ht, hh, hd, rfl, hl⟩ := step_inv h
  dsimp only at ht hh hd
  subst ht hh
  obtain ⟨L0, R0, ht0, hh0, hJ⟩ := hc
  dsimp only at ht0 hh0 hJ
  obtain ⟨rfl, rfl⟩ := List.append_inj ht0 hh0
  rw [mem_delta] at hd
  cases hd with
  | idleL =>
    refine inv_idle g val ?_ ?_
    · rw [fm_append]
      exact hJ
    · simp only [LBAMove.moveHead, List.length_append, List.length_cons]
      omega
  | idleR =>
    refine inv_idle g val ?_ ?_
    · rw [fm_append]
      exact hJ
    · simp only [LBAMove.legal] at hl
      simp only [LBAMove.moveHead, List.length_append, List.length_cons]
      omega
  | begin =>
    exact ⟨L, x :: R, rfl, rfl, fm val L, by simp, by simpa [J] using hJ⟩
  | startChk _ _ hb =>
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (ofHead_start hb)
    exact ⟨[], x :: R, rfl, rfl, rfl, hJ⟩
  | skip =>
    obtain ⟨P, hP, hD⟩ := hJ
    refine ⟨L ++ [none], R, by simp, by simp [LBAMove.moveHead], P, ?_, ?_⟩
    · rw [fm_append, fm_cons_none, fm_nil, List.append_nil, hP]
    · rw [fm_cons_none] at hD
      exact hD
  | matchMid k i i' s y b h1 h2 h3 =>
    obtain ⟨P, hP, hD⟩ := hJ
    refine ⟨L ++ [y], R, by simp, by simp [LBAMove.moveHead], P, ?_, ?_⟩
    · rw [h2, List.take_add_one, fm_append, fm_cons, fm_nil, hP, h3]
      simp
    · rw [h2, List.take_add_one, h1]
      rw [fm_cons_some] at hD
      simpa using hD
  | matchEnd k i s y b h1 h2 h3 =>
    obtain ⟨P, hP, hD⟩ := hJ
    have hmem : g.rules[k] ∈ g.rules := List.getElem_mem _
    have hlen := (hcs _ hmem).2
    have hl' : g.rules[k].1.take i ++ (g.rules[k].1[(i : ℕ)]?).toList = g.rules[k].1 := by
      rw [← List.take_add_one]
      exact List.take_of_length_le (by omega)
    have hr' : g.rules[k].2.take i ++ (g.rules[k].2[(i : ℕ)]?).toList = g.rules[k].2 := by
      rw [← List.take_add_one]
      exact List.take_of_length_le (by omega)
    have e1 : fm val (L ++ y :: R) =
        (P ++ (g.rules[k].1.take i ++ (g.rules[k].1[(i : ℕ)]?).toList)) ++ fm val R := by
      rw [fm_append, fm_cons, hP, h3]
      simp
    have e2 : P ++ g.rules[k].2.take i ++ fm val (some s :: R) =
        (P ++ (g.rules[k].2.take i ++ (g.rules[k].2[(i : ℕ)]?).toList)) ++ fm val R := by
      rw [fm_cons_some, h1]
      simp
    rw [hl'] at e1
    rw [e2, hr'] at hD
    have hstep : Cslib.Decidability.Rewriting.Step g.rules
        (P ++ g.rules[k].1 ++ fm val R) (P ++ g.rules[k].2 ++ fm val R) :=
      Cslib.Decidability.Rewriting.Step.mk P (fm val R)
        (show (g.rules[k].1, g.rules[k].2) ∈ g.rules from hmem)
    refine inv_idle g val ?_ (by simp [LBAMove.moveHead])
    rw [e1]
    exact Relation.ReflTransGen.head hstep hD
  | chk0Blank =>
    obtain ⟨h1, h2⟩ := hJ
    refine ⟨L ++ [none], R, by simp, by simp [LBAMove.moveHead], ?_, ?_⟩
    · rw [fm_append, fm_cons_none, fm_nil, List.append_nil, h1]
    · rw [fm_append, fm_cons_none, fm_nil, List.append_nil]
      rw [fm_cons_none] at h2
      exact h2
  | chk0S s b hs =>
    obtain ⟨h1, h2⟩ := hJ
    refine ⟨L ++ [some s], R, by simp, by simp [LBAMove.moveHead], ?_, ?_⟩
    · rw [fm_append, fm_cons_some, fm_nil, h1, hs]
      rfl
    · rw [fm_append, fm_cons_some, fm_nil]
      rw [fm_cons_some] at h2
      simpa using h2
  | chk0Acc s b hs hb =>
    have hR : R.length = 0 := by have := ofHead_end hb; omega
    obtain rfl : R = [] := List.eq_nil_of_length_eq_zero hR
    obtain ⟨h1, h2⟩ := hJ
    refine ⟨L, [some s], rfl, rfl, ?_⟩
    rw [h1, fm_cons_some, fm_nil, hs] at h2
    exact h2
  | chk1Blank =>
    obtain ⟨h1, h2⟩ := hJ
    refine ⟨L ++ [none], R, by simp, by simp [LBAMove.moveHead], ?_, ?_⟩
    · rw [fm_append, fm_cons_none, fm_nil, List.append_nil, h1]
    · rw [fm_append, fm_cons_none, fm_nil, List.append_nil]
      rw [fm_cons_none] at h2
      exact h2
  | chk1Acc b hb =>
    have hR : R.length = 0 := by have := ofHead_end hb; omega
    obtain rfl : R = [] := List.eq_nil_of_length_eq_zero hR
    obtain ⟨h1, h2⟩ := hJ
    refine ⟨L, [none], rfl, rfl, ?_⟩
    rw [h1, fm_cons_none, fm_nil, List.append_nil] at h2
    exact h2

private theorem sound [Finite Sigma] (hcs : IsContextSensitive g) (emb : Γ → Sigma)
    (hemb : ∀ a, val (emb a) = Symbol.terminal a) {w : List Γ}
    (h : (mach.{u} g val).Accepts (w.map emb)) : w ∈ language g := by
  obtain ⟨c, hr, hacc⟩ := h
  have key : ∀ {c' : LBAConfig (St.{u} g.rules.length (bnd g)) Sigma},
      Relation.ReflTransGen (mach.{u} g val).Step ((mach.{u} g val).initCfg (w.map emb)) c' →
        Inv g val w c' := by
    intro c' hr'
    induction hr' with
    | refl =>
      refine ⟨[], (w.map emb).map some, rfl, rfl, ?_⟩
      change Derives g (fm val [] ++ fm val ((w.map emb).map some)) _
      rw [fm_nil, fm_init val emb hemb, List.nil_append]
      exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact inv_step g val hcs ih hs
  obtain ⟨L, R, -, -, hJ⟩ := key hr
  obtain ⟨st, t, hd⟩ := c
  change st = .acc at hacc
  subst hacc
  exact hJ

/-! ### Completeness -/

private theorem roam_right [Finite Sigma] {t : List (Option Sigma)} {h : ℕ} :
    ∀ d, h + d < t.length →
      Relation.ReflTransGen (mach.{u} g val).Step ⟨.idle, t, h⟩ ⟨.idle, t, h + d⟩
  | 0, _ => .refl
  | d + 1, hd => by
    refine Relation.ReflTransGen.tail (roam_right d (by omega)) ?_
    exact step_keep (mv := .right) (by omega) ((mem_delta g val).2 (Tr.idleR _ _))
      (by change h + d + 1 < t.length; omega)

private theorem roam_left [Finite Sigma] {t : List (Option Sigma)} {h : ℕ} :
    ∀ d, h + d < t.length →
      Relation.ReflTransGen (mach.{u} g val).Step ⟨.idle, t, h + d⟩ ⟨.idle, t, h⟩
  | 0, _ => .refl
  | d + 1, hd => by
    refine Relation.ReflTransGen.head ?_ (roam_left d (by omega))
    have hs := step_keep (M := mach.{u} g val) (q := .idle) (q' := .idle) (mv := .left)
      (h := h + (d + 1)) (t := t) hd ((mem_delta g val).2 (Tr.idleL _ _))
      (by change 0 < h + (d + 1) ∧ h + (d + 1) < t.length; omega)
    have e : LBAMove.moveHead .left (h + (d + 1)) = h + d := by
      simp only [LBAMove.moveHead]
      omega
    rw [e] at hs
    exact hs

private theorem roam [Finite Sigma] {t : List (Option Sigma)} {h h' : ℕ}
    (hh : h < t.length) (hh' : h' < t.length) :
    Relation.ReflTransGen (mach.{u} g val).Step ⟨.idle, t, h⟩ ⟨.idle, t, h'⟩ := by
  rcases le_total h h' with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact roam_right g val d hh'
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact roam_left g val d hh

private theorem exists_write (hsurj : ∀ s ∈ g.rules.flatMap Prod.fst, ∃ σ, val σ = s)
    (k : Fin g.rules.length) (j : ℕ) : ∃ y : Option Sigma, y.map val = g.rules[k].1[j]? := by
  cases hj : g.rules[k].1[j]? with
  | none => exact ⟨none, rfl⟩
  | some a =>
    obtain ⟨σ, hσ⟩ := hsurj a
      (List.mem_flatMap.2 ⟨g.rules[k], List.getElem_mem _, List.mem_of_getElem? hj⟩)
    exact ⟨some σ, by simp [hσ]⟩

private theorem run [Finite Sigma] (hcs : IsContextSensitive g)
    (hsurj : ∀ s ∈ g.rules.flatMap Prod.fst, ∃ σ, val σ = s)
    (k : Fin g.rules.length) (q : List (Symbol Γ N)) :
    ∀ (R L : List (Option Sigma)) (i : Fin (bnd g)), (i : ℕ) < g.rules[k].2.length →
      fm val R = g.rules[k].2.drop i ++ q →
      ∃ R1 h1, Relation.ReflTransGen (mach.{u} g val).Step
          ⟨.app k i, L ++ R, L.length⟩ ⟨.idle, L ++ R1, h1⟩ ∧
        fm val R1 = g.rules[k].1.drop i ++ q ∧ R1.length = R.length ∧
        h1 < L.length + R.length := by
  have hmem : g.rules[k] ∈ g.rules := List.getElem_mem _
  have hlen := (hcs _ hmem).2
  have hbnd := len_le_sum _ _ hmem
  have hne : ∀ (R : List (Option Sigma)) (i : ℕ), i < g.rules[k].2.length →
      fm val R = g.rules[k].2.drop i ++ q → R ≠ [] := by
    rintro R i hi hR rfl
    have : g.rules[k].2.drop i = [] := (List.append_eq_nil_iff.1 hR.symm).1
    rw [List.drop_eq_nil_iff] at this
    omega
  intro R
  induction R with
  | nil =>
    intro L i hi hR
    exact absurd rfl (hne [] i hi hR)
  | cons x R ih =>
    intro L i hi hR
    cases x with
    | none =>
      rw [fm_cons_none] at hR
      have hR0 := hne R i hi hR
      have hRl : 0 < R.length := List.length_pos_iff.2 hR0
      have hs : (mach.{u} g val).Step ⟨.app k i, L ++ none :: R, L.length⟩
          ⟨.app k i, L ++ none :: R, L.length + 1⟩ :=
        step_mk ((mem_delta g val).2 (Tr.skip k i _))
          (by change L.length + 1 < L.length + R.length + 1; omega)
      obtain ⟨R1, h1, hr, hf, hl, hh⟩ := ih (L ++ [none]) i hi hR
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton] at hr hh
      refine ⟨none :: R1, h1, Relation.ReflTransGen.head hs hr, ?_, ?_, ?_⟩
      · rw [fm_cons_none, hf]
      · simp [hl]
      · simp only [List.length_cons]
        omega
    | some s =>
      rw [fm_cons_some, List.drop_eq_getElem_cons hi, List.cons_append] at hR
      obtain ⟨hs1, hR'⟩ := List.cons.inj hR
      have h1 : g.rules[k].2[(i : ℕ)]? = some (val s) := by
        rw [hs1]
        exact List.getElem?_eq_getElem hi
      obtain ⟨y, hy⟩ := exists_write g val hsurj k i
      by_cases hend : (i : ℕ) + 1 = g.rules[k].2.length
      · have hs : (mach.{u} g val).Step ⟨.app k i, L ++ some s :: R, L.length⟩
            ⟨.idle, L ++ y :: R, L.length⟩ :=
          step_mk ((mem_delta g val).2 (Tr.matchEnd k i s y _ h1 hend hy))
            (by change L.length < L.length + R.length + 1; omega)
        refine ⟨y :: R, L.length, .single hs, ?_, rfl, by simp⟩
        rw [fm_cons, hy, hR', List.drop_eq_nil_of_le (by omega), List.nil_append,
          List.drop_eq_getElem?_toList_append (l := g.rules[k].1) (i := i),
          List.drop_eq_nil_of_le (as := g.rules[k].1) (by omega), List.append_nil]
      · have hlt : (i : ℕ) + 1 < g.rules[k].2.length := by omega
        let i' : Fin (bnd g) := ⟨i + 1, by unfold bnd; omega⟩
        have hR0 := hne R (i + 1) hlt hR'
        have hRl : 0 < R.length := List.length_pos_iff.2 hR0
        have hs : (mach.{u} g val).Step ⟨.app k i, L ++ some s :: R, L.length⟩
            ⟨.app k i', L ++ y :: R, L.length + 1⟩ :=
          step_mk ((mem_delta g val).2 (Tr.matchMid k i i' s y _ h1 rfl hy))
            (by change L.length + 1 < L.length + R.length + 1; omega)
        obtain ⟨R1, h1', hr, hf, hl, hh⟩ := ih (L ++ [y]) i' hlt hR'
        simp only [List.append_assoc, List.singleton_append, List.length_append,
          List.length_singleton] at hr hh
        have hi' : (i' : ℕ) = i + 1 := rfl
        rw [hi'] at hf
        refine ⟨y :: R1, h1', Relation.ReflTransGen.head hs hr, ?_, ?_, ?_⟩
        · rw [fm_cons, hy, hf, ← List.append_assoc, ← List.drop_eq_getElem?_toList_append]
        · simp [hl]
        · simp only [List.length_cons]
          omega

private theorem back_one [Finite Sigma] (hcs : IsContextSensitive g)
    (hsurj : ∀ s ∈ g.rules.flatMap Prod.fst, ∃ σ, val σ = s)
    {l r p q : List (Symbol Γ N)} (hr : (l, r) ∈ g.rules)
    {t : List (Option Sigma)} {h : ℕ} (hh : h < t.length) (ht : fm val t = p ++ r ++ q) :
    ∃ t1 h1, h1 < t1.length ∧ fm val t1 = p ++ l ++ q ∧
      Relation.ReflTransGen (mach.{u} g val).Step ⟨.idle, t, h⟩ ⟨.idle, t1, h1⟩ := by
  obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.1 hr
  let K : Fin g.rules.length := ⟨k, hk⟩
  have hK : g.rules[K] = (l, r) := hkr
  have hlr := hcs _ hr
  dsimp only at hlr
  have hl0 : l ≠ [] := by
    rintro rfl
    simp at hlr
  have hr0 : 0 < r.length := by
    have := List.length_pos_iff.2 hl0
    omega
  have ht' : fm val t = p ++ (r ++ q) := by rw [ht, List.append_assoc]
  obtain ⟨L, R, rfl, hL, hR⟩ := List.filterMap_eq_append_iff.1 ht'
  change fm val L = p at hL
  change fm val R = r ++ q at hR
  have hRl : 0 < R.length := by
    rcases R with _ | ⟨z, R⟩
    · rw [fm_nil] at hR
      have := congrArg List.length hR
      simp only [List.length_nil, List.length_append] at this
      omega
    · simp
  have hi : ((⟨0, bnd_pos g⟩ : Fin (bnd g)) : ℕ) < g.rules[K].2.length := by
    rw [hK]
    exact hr0
  obtain ⟨R1, h1, hrun, hf, hl1, hh1⟩ := run g val hcs hsurj K q R L ⟨0, bnd_pos g⟩ hi
    (by rw [hK]; simpa using hR)
  refine ⟨L ++ R1, h1, ?_, ?_, ?_⟩
  · simp only [List.length_append, hl1]
    exact hh1
  · rw [fm_append, hf, hK, hL]
    simp
  · have hLt : L.length < (L ++ R).length := by
      simp only [List.length_append]
      omega
    refine (roam g val hh hLt).trans ?_
    refine Relation.ReflTransGen.head ?_ hrun
    exact step_keep (mv := .stay) hLt ((mem_delta g val).2 (Tr.begin _ _ K)) hLt

private theorem back [Finite Sigma] (hcs : IsContextSensitive g)
    (hsurj : ∀ s ∈ g.rules.flatMap Prod.fst, ∃ σ, val σ = s)
    {u v : List (Symbol Γ N)} (huv : Derives g u v) :
    ∀ {t : List (Option Sigma)} {h : ℕ}, h < t.length → fm val t = v →
      ∃ t' h', h' < t'.length ∧ fm val t' = u ∧
        Relation.ReflTransGen (mach.{u} g val).Step ⟨.idle, t, h⟩ ⟨.idle, t', h'⟩ := by
  change Relation.ReflTransGen (Cslib.Decidability.Rewriting.Step g.rules) u v at huv
  induction huv with
  | refl => exact fun hh ht => ⟨_, _, hh, ht, .refl⟩
  | tail _ hbc ih =>
    intro t h hh ht
    cases hbc with
    | mk p q hr =>
      obtain ⟨t1, h1, hh1, ht1, hr1⟩ := back_one g val hcs hsurj hr hh ht
      obtain ⟨t', h', hh', ht', hr'⟩ := ih hh1 ht1
      exact ⟨t', h', hh', ht', hr1.trans hr'⟩

private theorem derives_length (hcs : IsContextSensitive g) {u v : List (Symbol Γ N)}
    (h : Derives g u v) : u.length ≤ v.length := by
  change Relation.ReflTransGen (Cslib.Decidability.Rewriting.Step g.rules) u v at h
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    cases hbc with
    | mk p q hr =>
      have := (hcs _ hr).2
      dsimp only at this
      simp only [List.length_append] at ih ⊢
      omega

private theorem scan [Finite Sigma] {q : St.{u} g.rules.length (bnd g)}
    (hq : ∀ b, Tr g val q none b (q, none, .right)) (X : List (Option Sigma)) (hX : X ≠ []) :
    ∀ (L2 L1 : List (Option Sigma)), (∀ z ∈ L2, z = none) →
      Relation.ReflTransGen (mach.{u} g val).Step ⟨q, L1 ++ (L2 ++ X), L1.length⟩
        ⟨q, L1 ++ (L2 ++ X), L1.length + L2.length⟩ := by
  intro L2
  induction L2 with
  | nil => intro L1 _; exact .refl
  | cons z L2 ih =>
    intro L1 hz
    obtain rfl : z = none := hz z (by simp)
    have hXl := List.length_pos_iff.2 hX
    have hs : (mach.{u} g val).Step ⟨q, L1 ++ none :: (L2 ++ X), L1.length⟩
        ⟨q, L1 ++ none :: (L2 ++ X), L1.length + 1⟩ :=
      step_mk ((mem_delta g val).2 (hq _))
        (by change L1.length + 1 < L1.length + (L2 ++ X).length + 1; simp; omega)
    have hr := ih (L1 ++ [none]) (fun z hz' => hz z (by simp [hz']))
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at hr
    have e : L1.length + (none :: L2).length = L1.length + 1 + L2.length := by
      simp only [List.length_cons]
      omega
    rw [e]
    exact Relation.ReflTransGen.head hs hr

private theorem accept_end [Finite Sigma] {t : List (Option Sigma)} {h : ℕ}
    (hh : h < t.length) (ht : fm val t = [Symbol.nonterminal g.initial]) :
    ∃ c, Relation.ReflTransGen (mach.{u} g val).Step ⟨.idle, t, h⟩ c ∧ c.state = .acc := by
  have h0 : 0 < t.length := by omega
  have r1 := roam g val hh h0
  have s2 : (mach.{u} g val).Step ⟨.idle, t, 0⟩ ⟨.chk0, t, 0⟩ :=
    step_keep (mv := .stay) h0 ((mem_delta g val).2 (Tr.startChk _ _ (ofHead_zero _))) h0
  obtain ⟨L, a, R, rfl, hL, ha, hR⟩ := List.filterMap_eq_cons_iff.1 ht
  obtain ⟨s, rfl, hs⟩ : ∃ s, a = some s ∧ val s = Symbol.nonterminal g.initial := by
    cases a with
    | none => simp at ha
    | some s => exact ⟨s, rfl, by simpa using ha⟩
  have hLn : ∀ z ∈ L, z = none := fun z hz => by simpa using hL z hz
  have hRn : ∀ z ∈ R, z = none := fun z hz => by
    simpa using (List.filterMap_eq_nil_iff.1 hR) z hz
  have r3 := scan g val (q := .chk0) (fun b => Tr.chk0Blank b) (some s :: R) (by simp) L [] hLn
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at r3
  rcases List.eq_nil_or_concat R with rfl | ⟨R0, z, rfl⟩
  · have s4 : (mach.{u} g val).Step ⟨.chk0, L ++ [some s], L.length⟩
        ⟨.acc, L ++ [some s], L.length⟩ :=
      step_mk ((mem_delta g val).2 (Tr.chk0Acc s _ hs (ofHead_end_mk (by simp))))
        (by change L.length < L.length + [].length + 1; simp)
    exact ⟨_, r1.trans (Relation.ReflTransGen.head s2 (r3.tail s4)), rfl⟩
  · simp only [List.concat_eq_append] at r1 s2 r3 hRn ⊢
    obtain rfl : z = none := hRn z (by simp)
    have s4 : (mach.{u} g val).Step ⟨.chk0, L ++ some s :: (R0 ++ [none]), L.length⟩
        ⟨.chk1, L ++ some s :: (R0 ++ [none]), L.length + 1⟩ :=
      step_mk ((mem_delta g val).2 (Tr.chk0S s _ hs))
        (by change L.length + 1 < L.length + (R0 ++ [none]).length + 1; simp)
    have r5 := scan g val (q := .chk1) (fun b => Tr.chk1Blank b) [none] (by simp) R0
      (L ++ [some s]) (fun z hz => hRn z (by simp [hz]))
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at r5
    have s6 : (mach.{u} g val).Step ⟨.chk1, (L ++ some s :: R0) ++ [none],
          (L ++ some s :: R0).length⟩
        ⟨.acc, (L ++ some s :: R0) ++ [none], (L ++ some s :: R0).length⟩ :=
      step_mk ((mem_delta g val).2 (Tr.chk1Acc _ (ofHead_end_mk (by simp))))
        (by change (L ++ some s :: R0).length < (L ++ some s :: R0).length + [].length + 1; simp)
    have e1 : (L ++ some s :: R0) ++ [none] = L ++ some s :: (R0 ++ [none]) := by simp
    have e2 : (L ++ some s :: R0).length = L.length + 1 + R0.length := by simp; omega
    rw [e1, e2] at s6
    exact ⟨_, r1.trans (Relation.ReflTransGen.head s2
      (r3.trans (Relation.ReflTransGen.head s4 (r5.tail s6)))), rfl⟩

private theorem complete [Finite Sigma] (hcs : IsContextSensitive g)
    (hsurj : ∀ s ∈ g.rules.flatMap Prod.fst, ∃ σ, val σ = s) (emb : Γ → Sigma)
    (hemb : ∀ a, val (emb a) = Symbol.terminal a) {w : List Γ} (hw : w ∈ language g) :
    (mach.{u} g val).Accepts (w.map emb) := by
  have hlen := derives_length g hcs hw
  simp only [List.length_map, List.length_singleton] at hlen
  have h0 : 0 < ((w.map emb).map some).length := by
    simp only [List.length_map]
    omega
  obtain ⟨t', h', hh', ht', hr⟩ := back g val hcs hsurj hw h0 (fm_init val emb hemb w)
  obtain ⟨c, hc, hst⟩ := accept_end g val hh' ht'
  exact ⟨c, hr.trans hc, hst⟩

end Construction

set_option linter.unusedDecidableInType false in
/-- **Every context-sensitive grammar over a finite alphabet has an LBA
recognizing it**: for every grammar `g` over a finite `Γ` with
`IsContextSensitive g`, there is a finite tape alphabet `Sigma` with an
input embedding `emb : Γ → Sigma` (the machine reads inputs as embedded
symbols and writes only symbols of `Sigma`) and a nondeterministic
linear bounded automaton over `Sigma` whose language, read back through
the embedding, is exactly the grammar's language. The finiteness of the
terminal alphabet is part of the statement, following the textbook
convention that alphabets are finite: quantifying an injection from an
arbitrary `Γ` into a finite type would have forced `Γ` to be finite
anyway, which a vacuous grammar over `Γ = ℕ` would have made false.
`CSGrammar` itself is the unrestricted grammar structure, so the
context-sensitivity hypothesis is essential: without it the claim
would cover shrinking (type-0) grammars, whose languages need not be
LBA-recognizable. The tape alphabet is quantified because the cited
reverse-derivation construction must store grammar nonterminals and
auxiliary markers on the tape, which the input terminals plus one blank
cannot hold: the machine's writable alphabet is `Option Sigma`, not
`Option Γ`. This is the context-sensitive-grammar-to-LBA direction of
the LBA/context-sensitive equivalence (the reverse-derivation LBA: the
machine nondeterministically runs the grammar's productions backwards
from the input word to the start symbol, staying inside the input's
`n` cells). The LBA observes the tape boundaries: its transition
function sees the boundary tag (`LBABoundary`) of the head position,
and the grammar-construction cells carry the same tag. This is
essential, not incidental: a boundary-blind machine has every
accepting run on `w` replay on every `w ++ v`, so it could not
recognize e.g. the `[true]`-only language of the sole-rule grammar
`S → true`.
The opposite direction is partly proved in
`CSLibExt/Computability/Languages/ContextSensitive/LBA.lean`
(`lba_accepts_implies_grammar_derives`: an LBA accepting a nonempty word
implies the grammar derives it). The other half of that direction
(if the grammar derives a nonempty word, the LBA accepts it) is the
separate wanted theorem `lba_grammar_derives_implies_accepts` in
`WantedExt/TheoryOfComputation/LBAGrammarSoundness.lean`; no
soundness invariant for it is claimed in `CSLibExt`.
Source: Sipser, *Introduction to the Theory of Computation*, 3rd ed.,
Cengage, 2013, §5.1; Hopcroft-Motwani-Ullman, *Introduction to Automata
Theory, Languages, and Computation*, 3rd ed., Pearson, 2007, §11.1. -/
public theorem csg_implies_lba :
  ∀ {Γ N : Type*} [DecidableEq Γ] [Finite Γ] (g : Cslib.Language.CSGrammar Γ N),
    Cslib.Language.IsContextSensitive g →
    ∃ (Sigma : Type*) (_ : DecidableEq Sigma) (_ : Finite Sigma) (emb : Γ → Sigma),
      Function.Injective emb ∧
      ∃ (Q : Type*) (_ : Finite Q)
      (M : Cslib.Language.LinearBoundedAutomaton Q Sigma),
        Cslib.Language.language g =
          {w | ∃ w' : List Sigma, w' = w.map emb ∧
            Cslib.Language.LinearBoundedAutomaton.Accepts (M := M) w'}
    := by
  intro Γ N _ _ g hcs
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Γ
  let val : ULift (Fin n ⊕ Fin (g.rules.flatMap Prod.fst).length) → Symbol Γ N :=
    fun σ => Sum.elim (fun i => Symbol.terminal (e.symm i))
      (fun j => (g.rules.flatMap Prod.fst)[j]) σ.down
  have hsurj : ∀ s ∈ g.rules.flatMap Prod.fst, ∃ σ, val σ = s := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs
    exact ⟨ULift.up (Sum.inr ⟨j, hj⟩), rfl⟩
  let emb : Γ → ULift (Fin n ⊕ Fin (g.rules.flatMap Prod.fst).length) :=
    fun a => ULift.up (Sum.inl (e a))
  have hemb : ∀ a, val (emb a) = Symbol.terminal a := fun a => by simp [val, emb]
  refine ⟨ULift (Fin n ⊕ Fin (g.rules.flatMap Prod.fst).length), inferInstance, inferInstance,
    emb, ?_, St g.rules.length (bnd g), inferInstance, mach g val, ?_⟩
  · intro a b hab
    simpa [emb] using hab
  · ext w
    constructor
    · intro hw
      exact ⟨_, rfl, complete g val hcs hsurj emb hemb hw⟩
    · rintro ⟨_, rfl, hacc⟩
      exact sound g val hcs emb hemb hacc

end Cslib.CSGToLBAWanted
