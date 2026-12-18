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
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Machines.Turing.MultiTape.Relabel
import Mathlib.Data.Set.Finite.List
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# PP is contained in PSPACE

This module proves `pp_subset_pspace`: every decision problem in `PP` belongs to `PSPACE`.

`PP` is defined through polynomial-time verifiers, which are Mathlib's multi-stack machines
(`Turing.FinTM2`), while `PSPACE` is defined on CSLib's multi-tape machines. The proof has two
parts.

* **Multi-stack programs run on multi-tape machines in the same space.** A multi-stack program with
  finitely many labels and internal states is simulated by a multi-tape machine with one work tape
  for each pair of a stack and a symbol that the program can push or receive as input. Such a tape
  holds `true` exactly at the positions of that stack holding that symbol, and all the heads of a
  stack rest on its top. The program may have infinite stack alphabets: it can only push finitely
  many symbols. A program that halts on every input with stacks of polynomial length therefore
  decides its language in polynomial space.
* **Counting accepted random strings with binary counters.** Given a verifier `R` and a polynomial
  `p` witnessing that a language is in `PP`, a multi-stack program first computes `m = p(|x|)` with
  a polynomial-time machine writing `p(|x|)` in unary. It then runs the machine of `R` on `(x, r)`
  for every `r ∈ {0,1}^m`, enumerating the strings `r` with a binary counter. It keeps a second
  binary counter of width `m + 2`, starting at `2^m - 1` and increased by `2` for each accepted `r`.
  The top bit of this counter is set exactly when more than half of the `2^m` strings are accepted.
  Every stack stays polynomially long, so the first part applies.

Sources: J. Gill, "Computational complexity of probabilistic Turing machines", SIAM Journal on
Computing 6 (1977), 675–695; S. Arora and B. Barak, Computational Complexity: A Modern Approach,
Cambridge University Press, 2009 (PP ⊆ PSPACE).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PPSubsetPSPACE

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

noncomputable section

open Turing

/-! ### Simulating a multi-stack machine on a multi-tape machine -/

section Sim

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

private def syms : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ syms q
  | .peek _ _ q => syms q
  | .pop _ _ q => syms q
  | .load _ q => syms q
  | .branch _ q₁ q₂ => syms q₁ ∪ syms q₂
  | .goto _ => ∅
  | .halt => ∅

private theorem syms_finite [Finite σ] (q : TM2.Stmt Γ Λ σ) : (syms q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | branch f q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto f => exact Set.finite_empty
  | halt => exact Set.finite_empty
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih

variable (K Γ Λ σ) in
/-- A multi-stack program with a start label and state, an input stack and an answer map. -/
private structure Prog where
  M : Λ → TM2.Stmt Γ Λ σ
  l₀ : Λ
  v₀ : σ
  k₀ : K
  ι : Bool → Γ k₀
  out : σ → Bool

variable [Finite Λ] [Finite σ]

private def G (pr : Prog K Γ Λ σ) : Set (Σ k, Γ k) :=
  (⋃ l, syms (pr.M l)) ∪ Set.range (fun b => (⟨pr.k₀, pr.ι b⟩ : Σ k, Γ k))

private theorem G_finite (pr : Prog K Γ Λ σ) : (G pr).Finite :=
  (Set.finite_iUnion fun l => syms_finite (pr.M l)).union (Set.finite_range _)

private abbrev Track (pr : Prog K Γ Λ σ) := ↥(G pr)

private instance {pr : Prog K Γ Λ σ} : Finite (Track pr) := (G_finite pr).to_subtype

private abbrev nT (pr : Prog K Γ Λ σ) : ℕ := Nat.card (Track pr)

private def eT (pr : Prog K Γ Λ σ) : Track pr ≃ Fin (nT pr) := Finite.equivFin _

open Classical in
private def Qs (pr : Prog K Γ Λ σ) : Finset (TM2.Stmt Γ Λ σ) :=
  (@Finset.univ Λ (Fintype.ofFinite Λ)).biUnion fun l => TM2.stmts₁ (pr.M l)

omit [Finite σ] in
private theorem Qs_main (pr : Prog K Γ Λ σ) (l : Λ) : pr.M l ∈ Qs pr := by
  classical
  simp only [Qs, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨l, TM2.stmts₁_self⟩

omit [Finite σ] in
private theorem Qs_sub (pr : Prog K Γ Λ σ) {q q' : TM2.Stmt Γ Λ σ} (hq : q ∈ Qs pr)
    (h : q' ∈ TM2.stmts₁ q) : q' ∈ Qs pr := by
  classical
  simp only [Qs, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq ⊢
  obtain ⟨l, hl⟩ := hq
  exact ⟨l, TM2.stmts₁_trans hl h⟩

private inductive St (pr : Prog K Γ Λ σ) where
  | ld
  | ld2
  | ld3 (b : Bool)
  | run (q : TM2.Stmt Γ Λ σ) (hq : q ∈ Qs pr) (v : σ) (half : Bool)

private def St.code {pr : Prog K Γ Λ σ} : St pr → Unit ⊕ Unit ⊕ Bool ⊕ ({q // q ∈ Qs pr} × σ × Bool)
  | .ld => .inl ()
  | .ld2 => .inr (.inl ())
  | .ld3 b => .inr (.inr (.inl b))
  | .run q hq v h => .inr (.inr (.inr (⟨q, hq⟩, v, h)))

private instance {pr : Prog K Γ Λ σ} : Finite (St pr) :=
  Finite.of_injective St.code (by
    rintro (_ | _ | _ | ⟨q, hq, v, h⟩) (_ | _ | _ | ⟨q', hq', v', h'⟩) e <;>
      simp_all [St.code])

open Classical in
private def topOf (pr : Prog K Γ Λ σ) (ws : Fin (nT pr) → Option Bool) (k : K) :
    Option (Γ k) :=
  if h : ∃ γ : Γ k, ∃ hm : (⟨k, γ⟩ : Σ k, Γ k) ∈ G pr, ws (eT pr ⟨⟨k, γ⟩, hm⟩) = some true then
    some h.choose
  else none

private def noop (pr : Prog K Γ Λ σ) : Fin (nT pr) → Option (Option Bool) × SignType :=
  fun _ => (none, 0)

private def mvR [DecidableEq K] (pr : Prog K Γ Λ σ) (k : K) :
    Fin (nT pr) → Option (Option Bool) × SignType :=
  fun i => if ((eT pr).symm i).1.1 = k then (none, 1) else (none, 0)

open Classical in
private def wr [DecidableEq K] (pr : Prog K Γ Λ σ) (k : K) (γ : Γ k) :
    Fin (nT pr) → Option (Option Bool) × SignType :=
  fun i => if ((eT pr).symm i).1.1 = k then
    (some (some (decide (((eT pr).symm i).1 = ⟨k, γ⟩))), 0) else (none, 0)

private def er [DecidableEq K] (pr : Prog K Γ Λ σ) (k : K) (mv : Bool) :
    Fin (nT pr) → Option (Option Bool) × SignType :=
  fun i => if ((eT pr).symm i).1.1 = k then (some none, if mv then -1 else 0) else (none, 0)

omit [Finite Λ] [Finite σ] in
private theorem mem_push {k : K} {f : σ → Γ k} {q : TM2.Stmt Γ Λ σ} :
    q ∈ TM2.stmts₁ (TM2.Stmt.push k f q) := by
  classical
  simp [TM2.stmts₁, TM2.stmts₁_self]

omit [Finite Λ] [Finite σ] in
private theorem mem_peek {k : K} {f : σ → Option (Γ k) → σ} {q : TM2.Stmt Γ Λ σ} :
    q ∈ TM2.stmts₁ (TM2.Stmt.peek k f q) := by
  classical
  simp [TM2.stmts₁, TM2.stmts₁_self]

omit [Finite Λ] [Finite σ] in
private theorem mem_pop {k : K} {f : σ → Option (Γ k) → σ} {q : TM2.Stmt Γ Λ σ} :
    q ∈ TM2.stmts₁ (TM2.Stmt.pop k f q) := by
  classical
  simp [TM2.stmts₁, TM2.stmts₁_self]

omit [Finite Λ] [Finite σ] in
private theorem mem_load {a : σ → σ} {q : TM2.Stmt Γ Λ σ} :
    q ∈ TM2.stmts₁ (TM2.Stmt.load a q) := by
  classical
  simp [TM2.stmts₁, TM2.stmts₁_self]

omit [Finite Λ] [Finite σ] in
private theorem mem_branch₁ {f : σ → Bool} {q₁ q₂ : TM2.Stmt Γ Λ σ} :
    q₁ ∈ TM2.stmts₁ (TM2.Stmt.branch f q₁ q₂) := by
  classical
  simp [TM2.stmts₁, TM2.stmts₁_self]

omit [Finite Λ] [Finite σ] in
private theorem mem_branch₂ {f : σ → Bool} {q₁ q₂ : TM2.Stmt Γ Λ σ} :
    q₂ ∈ TM2.stmts₁ (TM2.Stmt.branch f q₁ q₂) := by
  classical
  simp [TM2.stmts₁, TM2.stmts₁_self]

private def runTr [DecidableEq K] (pr : Prog K Γ Λ σ) (ws : Fin (nT pr) → Option Bool) :
    (q : TM2.Stmt Γ Λ σ) → q ∈ Qs pr → σ → Bool → Action (nT pr) Bool (St pr)
  | .push k f q, hq, v, false => ⟨0, mvR pr k, none, some (.run (.push k f q) hq v true)⟩
  | .push k f q, hq, v, true =>
      ⟨0, wr pr k (f v), none, some (.run q (Qs_sub pr hq mem_push) v false)⟩
  | .peek k f q, hq, v, _ =>
      ⟨0, noop pr, none, some (.run q (Qs_sub pr hq mem_peek) (f v (topOf pr ws k)) false)⟩
  | .pop k f q, hq, v, _ =>
      ⟨0, er pr k (topOf pr ws k).isSome, none,
        some (.run q (Qs_sub pr hq mem_pop) (f v (topOf pr ws k)) false)⟩
  | .load a q, hq, v, _ => ⟨0, noop pr, none, some (.run q (Qs_sub pr hq mem_load) (a v) false)⟩
  | .branch f q₁ q₂, hq, v, _ =>
      ⟨0, noop pr, none, some (bif f v then .run q₁ (Qs_sub pr hq mem_branch₁) v false
        else .run q₂ (Qs_sub pr hq mem_branch₂) v false)⟩
  | .goto f, _, v, _ => ⟨0, noop pr, none, some (.run (pr.M (f v)) (Qs_main pr _) v false)⟩
  | .halt, _, v, _ => ⟨0, noop pr, some (pr.out v), none⟩

private def tr [DecidableEq K] (pr : Prog K Γ Λ σ) (s : St pr) (inp : Option Bool)
    (ws : Fin (nT pr) → Option Bool) :
    Action (nT pr) Bool (St pr) :=
  match s with
  | .ld => match inp with
    | none => ⟨.neg, noop pr, none, some .ld2⟩
    | some _ => ⟨.pos, noop pr, none, some .ld⟩
  | .ld2 => match inp with
    | none => ⟨0, noop pr, none, some (.run (pr.M pr.l₀) (Qs_main pr _) pr.v₀ false)⟩
    | some b => ⟨0, mvR pr pr.k₀, none, some (.ld3 b)⟩
  | .ld3 b => ⟨.neg, wr pr pr.k₀ (pr.ι b), none, some .ld2⟩
  | .run q hq v h => runTr pr ws q hq v h

private def mach [DecidableEq K] (pr : Prog K Γ Λ σ) : MultiTapeTM (nT pr) Bool (St pr) :=
  MultiTapeTM.ofTr .ld (tr pr)

/-! #### Stacks as one-hot tracks -/

open Classical in
private def cell {k : K} (s : List (Γ k)) (t : Σ k, Γ k) (z : ℤ) : Option Bool :=
  if 1 ≤ z then (s.reverse[(z - 1).toNat]?).map (fun γ => decide (t = ⟨k, γ⟩)) else none

omit [Finite Λ] [Finite σ] in
private theorem cell_nil {k : K} (t : Σ k, Γ k) : cell ([] : List (Γ k)) t = fun _ => none := by
  funext z; simp [cell]

omit [Finite Λ] [Finite σ] in
open Classical in
private theorem cell_length {k : K} (s : List (Γ k)) (t : Σ k, Γ k) :
    cell s t s.length = s.head?.map (fun γ => decide (t = ⟨k, γ⟩)) := by
  cases s with
  | nil => simp [cell]
  | cons a s =>
    have hm : ((((a :: s).length : ℕ) : ℤ) - 1).toNat = s.length := by simp
    have h1 : (1 : ℤ) ≤ (((a :: s).length : ℕ) : ℤ) := by simp
    simp only [cell, h1, ↓reduceIte, hm, List.reverse_cons]
    rw [List.getElem?_append_right (by simp)]
    simp

omit [Finite Λ] [Finite σ] in
private theorem cell_eq_of_lt {k : K} (s : List (Γ k)) (a : Γ k) (t : Σ k, Γ k) (z : ℤ)
    (hz : z ≠ (s.length : ℤ) + 1) : cell (a :: s) t z = cell s t z := by
  unfold cell
  split_ifs with h1
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = (m : ℤ) + 1 := ⟨(z - 1).toNat, by omega⟩
    have hm : ((m : ℤ) + 1 - 1).toNat = m := by simp
    rw [hm, List.reverse_cons, List.getElem?_append]
    split_ifs with h2
    · rfl
    · simp only [List.length_reverse] at h2
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · rfl

omit [Finite Λ] [Finite σ] in
open Classical in
private theorem cell_push {k : K} (s : List (Γ k)) (t : Σ k, Γ k) (γ : Γ k) :
    Function.update (cell s t) ((s.length : ℤ) + 1) (some (decide (t = ⟨k, γ⟩))) =
      cell (γ :: s) t := by
  funext z
  by_cases hz : z = (s.length : ℤ) + 1
  · subst hz
    rw [Function.update_self]
    have := cell_length (γ :: s) t
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.head?_cons,
      Option.map_some] at this
    rw [this]
  · rw [Function.update_of_ne hz, cell_eq_of_lt s γ t z hz]

omit [Finite Λ] [Finite σ] in
private theorem cell_pop {k : K} (s : List (Γ k)) (t : Σ k, Γ k) :
    Function.update (cell s t) (s.length : ℤ) none = cell s.tail t := by
  funext z
  cases s with
  | nil => by_cases hz : z = 0 <;> simp [cell, hz]
  | cons a s =>
    by_cases hz : z = ((a :: s).length : ℤ)
    · subst hz
      rw [Function.update_self, List.tail_cons]
      unfold cell
      split_ifs
      · rw [List.getElem?_eq_none (by simp)]
        rfl
      · rfl
    · rw [Function.update_of_ne hz, List.tail_cons,
        cell_eq_of_lt s a t z (by simpa using hz)]

/-- The stacks hold only symbols with tracks. -/
private def SymOK (pr : Prog K Γ Λ σ) (S : ∀ k, List (Γ k)) : Prop :=
  ∀ k, ∀ γ ∈ S k, (⟨k, γ⟩ : Σ k, Γ k) ∈ G pr

/-- The tapes of `c` hold the stacks `S`, one track per symbol, heads on the tops. -/
private structure Rep (pr : Prog K Γ Λ σ) {w : List Bool} (c : Cfg (nT pr) Bool (St pr) w)
    (S : ∀ k, List (Γ k)) : Prop where
  tape : ∀ t : Track pr, c.workTapes (eT pr t) = cell (S t.1.1) t.1
  pos : ∀ t : Track pr, c.workTapePos (eT pr t) = (S t.1.1).length

private theorem topOf_rep (pr : Prog K Γ Λ σ) {w : List Bool} {c : Cfg (nT pr) Bool (St pr) w}
    {S : ∀ k, List (Γ k)} (h : Rep pr c S) (hS : SymOK pr S) (k : K) :
    topOf pr c.workTapeSymbols k = (S k).head? := by
  classical
  have key : ∀ (γ : Γ k) (hm : (⟨k, γ⟩ : Σ k, Γ k) ∈ G pr),
      c.workTapeSymbols (eT pr ⟨⟨k, γ⟩, hm⟩) =
        (S k).head?.map (fun a => decide ((⟨k, γ⟩ : Σ k, Γ k) = ⟨k, a⟩)) := by
    intro γ hm
    simp only [Cfg.workTapeSymbols]
    rw [h.pos ⟨⟨k, γ⟩, hm⟩, h.tape ⟨⟨k, γ⟩, hm⟩, cell_length]
  unfold topOf
  split_ifs with hex
  · obtain ⟨hm, e⟩ := hex.choose_spec
    rw [key, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, hd⟩ := e
    rw [ha]
    simp only [decide_eq_true_eq, Sigma.mk.injEq, heq_eq_eq, true_and] at hd
    rw [hd]
  · cases hk : S k with
    | nil => rfl
    | cons a l => exact absurd ⟨a, hS k a (by simp [hk]), by rw [key, hk]; simp⟩ hex

/-- Head positions stay in `[0, b]`. -/
private def QB (pr : Prog K Γ Λ σ) {w : List Bool} (b : ℕ) (c : Cfg (nT pr) Bool (St pr) w) :
    Prop :=
  ∀ i, 0 ≤ c.workTapePos i ∧ c.workTapePos i ≤ b

omit [Finite σ] in
private theorem QB_mono (pr : Prog K Γ Λ σ) {w : List Bool} {b b' : ℕ} (hb : b ≤ b')
    {c : Cfg (nT pr) Bool (St pr) w} (h : QB pr b c) : QB pr b' c :=
  fun i => ⟨(h i).1, (h i).2.trans (by exact_mod_cast hb)⟩

private theorem QB_of_pos (pr : Prog K Γ Λ σ) {w : List Bool} {b : ℕ}
    {c : Cfg (nT pr) Bool (St pr) w} (f : Track pr → ℕ)
    (hp : ∀ t, c.workTapePos (eT pr t) = f t) (hb : ∀ t, f t ≤ b) : QB pr b c := by
  intro i
  obtain ⟨t, rfl⟩ := (eT pr).surjective i
  rw [hp]
  exact ⟨by positivity, by exact_mod_cast hb t⟩

private theorem QB_of_rep (pr : Prog K Γ Λ σ) {w : List Bool} {b : ℕ}
    {c : Cfg (nT pr) Bool (St pr) w} {S : ∀ k, List (Γ k)} (h : Rep pr c S)
    (hb : ∀ k, (S k).length ≤ b) : QB pr b c :=
  QB_of_pos pr _ h.pos fun _ => hb _

/-! #### Runs of the multi-tape machine -/

variable [DecidableEq K]

private theorem step_eq (pr : Prog K Γ Λ σ) {w : List Bool} (c : Cfg (nT pr) Bool (St pr) w)
    {s : St pr} (h : c.state = some s) :
    (mach pr).step c = (tr pr s c.inputSymbol c.workTapeSymbols).apply c := by
  rw [mach, Cslib.Turing.MultiTapeTM.step_ofTr]
  simp [Cslib.Turing.MultiTapeTM.stepWith, h]

/-- The run from `c` reaches `d` after `t` steps, through configurations satisfying `Q`. -/
private def Seg (pr : Prog K Γ Λ σ) {w : List Bool} (Q : Cfg (nT pr) Bool (St pr) w → Prop)
    (c : Cfg (nT pr) Bool (St pr) w) (t : ℕ) (d : Cfg (nT pr) Bool (St pr) w) : Prop :=
  (mach pr).runFrom c t = d ∧ ∀ n ≤ t, Q ((mach pr).runFrom c n)

private theorem Seg.zero (pr : Prog K Γ Λ σ) {w : List Bool}
    {Q : Cfg (nT pr) Bool (St pr) w → Prop} {c : Cfg (nT pr) Bool (St pr) w} (hc : Q c) :
    Seg pr Q c 0 c :=
  ⟨rfl, fun n hn => by rw [Nat.le_zero.mp hn]; exact hc⟩

private theorem Seg.cons (pr : Prog K Γ Λ σ) {w : List Bool}
    {Q : Cfg (nT pr) Bool (St pr) w → Prop} {c d : Cfg (nT pr) Bool (St pr) w} {t : ℕ}
    (hc : Q c) (h : Seg pr Q ((mach pr).step c) t d) : Seg pr Q c (t + 1) d := by
  refine ⟨by rw [Cslib.Turing.MultiTapeTM.runFrom_succ']; exact h.1, fun n hn => ?_⟩
  cases n with
  | zero => exact hc
  | succ n =>
    rw [Cslib.Turing.MultiTapeTM.runFrom_succ']
    exact h.2 n (by omega)

private theorem Seg.trans (pr : Prog K Γ Λ σ) {w : List Bool}
    {Q : Cfg (nT pr) Bool (St pr) w → Prop} {c d e : Cfg (nT pr) Bool (St pr) w} {t₁ t₂ : ℕ}
    (h₁ : Seg pr Q c t₁ d) (h₂ : Seg pr Q d t₂ e) : Seg pr Q c (t₁ + t₂) e := by
  refine ⟨by rw [MultiTapeTM.runFrom_add, h₁.1, h₂.1], fun n hn => ?_⟩
  by_cases hn₁ : n ≤ t₁
  · exact h₁.2 n hn₁
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hn₁)
    rw [MultiTapeTM.runFrom_add, h₁.1]
    exact h₂.2 m (by omega)

private theorem Seg.mono (pr : Prog K Γ Λ σ) {w : List Bool}
    {Q Q' : Cfg (nT pr) Bool (St pr) w → Prop} {c d : Cfg (nT pr) Bool (St pr) w} {t : ℕ}
    (hQ : ∀ c, Q c → Q' c) (h : Seg pr Q c t d) : Seg pr Q' c t d :=
  ⟨h.1, fun n hn => hQ _ (h.2 n hn)⟩

omit [DecidableEq K] in
private theorem rep_noop (pr : Prog K Γ Λ σ) {w : List Bool} {c : Cfg (nT pr) Bool (St pr) w}
    {S : ∀ k, List (Γ k)} (h : Rep pr c S) (a : Action (nT pr) Bool (St pr))
    (ha : a.workTapes = noop pr) : Rep pr (a.apply c) S :=
  ⟨fun t => by simp only [Action.apply, ha, noop]; exact h.tape t,
    fun t => by simp only [Action.apply, ha, noop, SignType.coe_zero, add_zero]; exact h.pos t⟩

private theorem pos_mvR (pr : Prog K Γ Λ σ) {w : List Bool} {c : Cfg (nT pr) Bool (St pr) w}
    {S : ∀ k, List (Γ k)} (h : Rep pr c S) (k : K) (a : Action (nT pr) Bool (St pr))
    (ha : a.workTapes = mvR pr k) (t : Track pr) :
    (a.apply c).workTapePos (eT pr t) = (S t.1.1).length + if t.1.1 = k then 1 else 0 := by
  simp only [Action.apply, ha, mvR, Equiv.symm_apply_apply, h.pos t]
  split_ifs <;> simp

private theorem rep_push (pr : Prog K Γ Λ σ) {w : List Bool} {c : Cfg (nT pr) Bool (St pr) w}
    {S : ∀ k, List (Γ k)} (h : Rep pr c S) (k : K) (γ : Γ k) (a₁ a₂ : Action (nT pr) Bool (St pr))
    (h₁ : a₁.workTapes = mvR pr k) (h₂ : a₂.workTapes = wr pr k γ) :
    Rep pr (a₂.apply (a₁.apply c)) (Function.update S k (γ :: S k)) := by
  classical
  constructor
  · rintro ⟨⟨k', γ'⟩, hm⟩
    simp only [Action.apply, h₁, h₂, mvR, wr, Equiv.symm_apply_apply]
    by_cases hk : k' = k
    · subst hk
      simp only [↓reduceIte, Function.update_self]
      rw [h.tape ⟨⟨k', γ'⟩, hm⟩, h.pos ⟨⟨k', γ'⟩, hm⟩]
      simpa using cell_push (S k') ⟨k', γ'⟩ γ
    · simp only [hk, ↓reduceIte, Function.update_of_ne hk]
      exact h.tape ⟨⟨k', γ'⟩, hm⟩
  · rintro ⟨⟨k', γ'⟩, hm⟩
    simp only [Action.apply, h₁, h₂, mvR, wr, Equiv.symm_apply_apply]
    by_cases hk : k' = k
    · subst hk
      simp only [↓reduceIte, Function.update_self, h.pos ⟨⟨k', γ'⟩, hm⟩]
      simp
    · simp only [hk, ↓reduceIte, Function.update_of_ne hk, h.pos ⟨⟨k', γ'⟩, hm⟩]
      simp

private theorem rep_pop (pr : Prog K Γ Λ σ) {w : List Bool} {c : Cfg (nT pr) Bool (St pr) w}
    {S : ∀ k, List (Γ k)} (h : Rep pr c S) (k : K) (a : Action (nT pr) Bool (St pr))
    (ha : a.workTapes = er pr k (S k).head?.isSome) :
    Rep pr (a.apply c) (Function.update S k (S k).tail) := by
  constructor
  · rintro ⟨⟨k', γ'⟩, hm⟩
    simp only [Action.apply, ha, er, Equiv.symm_apply_apply]
    by_cases hk : k' = k
    · subst hk
      simp only [↓reduceIte, Function.update_self]
      rw [h.tape ⟨⟨k', γ'⟩, hm⟩, h.pos ⟨⟨k', γ'⟩, hm⟩]
      exact cell_pop (S k') ⟨k', γ'⟩
    · simp only [hk, ↓reduceIte, Function.update_of_ne hk]
      exact h.tape ⟨⟨k', γ'⟩, hm⟩
  · rintro ⟨⟨k', γ'⟩, hm⟩
    simp only [Action.apply, ha, er, Equiv.symm_apply_apply]
    by_cases hk : k' = k
    · subst hk
      simp only [↓reduceIte, Function.update_self, h.pos ⟨⟨k', γ'⟩, hm⟩]
      cases S k' <;> simp
    · simp only [hk, ↓reduceIte, Function.update_of_ne hk, h.pos ⟨⟨k', γ'⟩, hm⟩]
      simp

omit [Finite σ] [DecidableEq K] in
private theorem apply_inputPos (pr : Prog K Γ Λ σ) {w : List Bool}
    (c : Cfg (nT pr) Bool (St pr) w) (X : Fin (nT pr) → Option (Option Bool) × SignType)
    (o : Option Bool) (s : Option (St pr)) :
    ((⟨0, X, o, s⟩ : Action (nT pr) Bool (St pr)).apply c).inputPos = c.inputPos := by
  simp [Action.apply]

omit [Finite Λ] [Finite σ] in
private theorem symOK_push (pr : Prog K Γ Λ σ) {S : ∀ k, List (Γ k)} (hS : SymOK pr S) {k : K}
    {γ : Γ k} (hγ : (⟨k, γ⟩ : Σ k, Γ k) ∈ G pr) : SymOK pr (Function.update S k (γ :: S k)) := by
  intro k' γ' h'
  by_cases hk : k' = k
  · subst hk
    rw [Function.update_self, List.mem_cons] at h'
    rcases h' with rfl | h'
    · exact hγ
    · exact hS _ _ h'
  · rw [Function.update_of_ne hk] at h'
    exact hS _ _ h'

omit [Finite Λ] [Finite σ] in
private theorem symOK_pop (pr : Prog K Γ Λ σ) {S : ∀ k, List (Γ k)} (hS : SymOK pr S) (k : K) :
    SymOK pr (Function.update S k (S k).tail) := by
  intro k' γ' h'
  by_cases hk : k' = k
  · subst hk
    rw [Function.update_self] at h'
    exact hS _ _ (List.mem_of_mem_tail h')
  · rw [Function.update_of_ne hk] at h'
    exact hS _ _ h'

omit [Finite Λ] [Finite σ] in
private theorem symOK_stepAux (pr : Prog K Γ Λ σ) :
    ∀ (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)), syms q ⊆ G pr → SymOK pr S →
      SymOK pr (TM2.stepAux q v S).stk := by
  intro q
  induction q with
  | push k f q ih =>
    intro v S hsy hS
    exact ih _ _ (fun x hx => hsy (Or.inr hx)) (symOK_push pr hS (hsy (Or.inl ⟨v, rfl⟩)))
  | peek k f q ih => exact fun v S hsy hS => ih _ _ hsy hS
  | pop k f q ih => exact fun v S hsy hS => ih _ _ hsy (symOK_pop pr hS k)
  | load a q ih => exact fun v S hsy hS => ih _ _ hsy hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S hsy hS
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ _ _ (fun x hx => hsy (Or.inr hx)) hS
    · exact ih₁ _ _ (fun x hx => hsy (Or.inl hx)) hS
  | goto f => exact fun v S _ hS => hS
  | halt => exact fun v S _ hS => hS

private theorem sim_stmt (pr : Prog K Γ Λ σ) {w : List Bool} (b : ℕ) :
    ∀ (q : TM2.Stmt Γ Λ σ) (hq : q ∈ Qs pr) (v : σ) (S : ∀ k, List (Γ k))
      (c : Cfg (nT pr) Bool (St pr) w), syms q ⊆ G pr → SymOK pr S →
      (∀ k, (S k).length + TM2Composition.pushes q ≤ b) → Rep pr c S →
      c.state = some (.run q hq v false) →
      ∃ t d, Seg pr (QB pr b) c t d ∧ d.inputPos = c.inputPos ∧
        ((∃ l, (TM2.stepAux q v S).l = some l ∧
            d.state = some (.run (pr.M l) (Qs_main pr l) (TM2.stepAux q v S).var false) ∧
            Rep pr d (TM2.stepAux q v S).stk ∧ d.output = c.output) ∨
          ((TM2.stepAux q v S).l = none ∧ d.state = none ∧
            d.output = c.output ++ [pr.out (TM2.stepAux q v S).var])) := by
  intro q
  induction q with
  | push k f q ih =>
    intro hq v S c hsy hS hb hrep hst
    have hb' : ∀ k, (S k).length ≤ b := fun k => by
      have := hb k; simp only [TM2Composition.pushes] at this; omega
    have hc : QB pr b c := QB_of_rep pr hrep hb'
    have e₁ : (mach pr).step c = (⟨0, mvR pr k, none,
        some (.run (.push k f q) hq v true)⟩ : Action (nT pr) Bool (St pr)).apply c := by
      rw [step_eq pr c hst]; rfl
    have hst₁ : ((mach pr).step c).state = some (.run (.push k f q) hq v true) := by
      rw [e₁]; rfl
    have hc₁ : QB pr b ((mach pr).step c) := by
      refine QB_of_pos pr (fun t => (S t.1.1).length + if t.1.1 = k then 1 else 0)
        (fun t => by
          rw [e₁, pos_mvR pr hrep k (⟨0, mvR pr k, none, some (.run (.push k f q) hq v true)⟩ :
            Action (nT pr) Bool (St pr)) rfl t]
          split_ifs <;> simp) fun t => ?_
      have := hb t.1.1
      simp only [TM2Composition.pushes] at this
      split_ifs <;> omega
    have e₂ : (mach pr).step ((mach pr).step c) = (⟨0, wr pr k (f v), none,
        some (.run q (Qs_sub pr hq mem_push) v false)⟩ : Action (nT pr) Bool (St pr)).apply
          ((mach pr).step c) := by
      rw [step_eq pr _ hst₁]; rfl
    have hrep₂ : Rep pr ((mach pr).step ((mach pr).step c)) (Function.update S k (f v :: S k)) := by
      rw [e₂, e₁]; exact rep_push pr hrep k (f v) _ _ rfl rfl
    have hst₂ : ((mach pr).step ((mach pr).step c)).state =
        some (.run q (Qs_sub pr hq mem_push) v false) := by rw [e₂]; rfl
    have hb₂ : ∀ k', (Function.update S k (f v :: S k) k').length +
        TM2Composition.pushes q ≤ b := by
      intro k'
      have := hb k'
      simp only [TM2Composition.pushes] at this
      by_cases hk : k' = k
      · subst hk; simp; omega
      · rw [Function.update_of_ne hk]; omega
    obtain ⟨t, d, hseg, hin, hres⟩ := ih (Qs_sub pr hq mem_push) v _ _
      (fun x hx => hsy (Or.inr hx)) (symOK_push pr hS (hsy (Or.inl ⟨v, rfl⟩))) hb₂ hrep₂ hst₂
    have hin₂ : ((mach pr).step ((mach pr).step c)).inputPos = c.inputPos := by
      rw [e₂, apply_inputPos, e₁, apply_inputPos]
    have hout₂ : ((mach pr).step ((mach pr).step c)).output = c.output := by
      rw [e₂, e₁]; simp [Action.apply]
    refine ⟨t + 1 + 1, d, Seg.cons pr hc (Seg.cons pr hc₁ hseg), hin.trans hin₂, ?_⟩
    simp only [TM2.stepAux]
    rw [hout₂] at hres
    exact hres
  | peek k f q ih =>
    intro hq v S c hsy hS hb hrep hst
    have hc : QB pr b c := QB_of_rep pr hrep fun k => by have := hb k; omega
    have e₁ : (mach pr).step c = (⟨0, noop pr, none,
        some (.run q (Qs_sub pr hq mem_peek) (f v (S k).head?) false)⟩ :
          Action (nT pr) Bool (St pr)).apply c := by
      rw [step_eq pr c hst, ← topOf_rep pr hrep hS k]; rfl
    obtain ⟨t, d, hseg, hin, hres⟩ := ih (Qs_sub pr hq mem_peek) (f v (S k).head?) S
      ((mach pr).step c) hsy hS
      (fun k => by have := hb k; simp only [TM2Composition.pushes] at this; omega)
      (by rw [e₁]; exact rep_noop pr hrep _ rfl) (by rw [e₁]; rfl)
    refine ⟨t + 1, d, Seg.cons pr hc hseg, by rw [hin, e₁, apply_inputPos], ?_⟩
    simp only [TM2.stepAux]
    rw [show ((mach pr).step c).output = c.output by rw [e₁]; simp [Action.apply]] at hres
    exact hres
  | pop k f q ih =>
    intro hq v S c hsy hS hb hrep hst
    have hc : QB pr b c := QB_of_rep pr hrep fun k => by have := hb k; omega
    have e₁ : (mach pr).step c = (⟨0, er pr k (S k).head?.isSome, none,
        some (.run q (Qs_sub pr hq mem_pop) (f v (S k).head?) false)⟩ :
          Action (nT pr) Bool (St pr)).apply c := by
      rw [step_eq pr c hst, ← topOf_rep pr hrep hS k]; rfl
    have hb₁ : ∀ k', (Function.update S k (S k).tail k').length +
        TM2Composition.pushes q ≤ b := by
      intro k'
      have := hb k'
      simp only [TM2Composition.pushes] at this
      by_cases hk : k' = k
      · subst hk; simp; omega
      · rw [Function.update_of_ne hk]; omega
    obtain ⟨t, d, hseg, hin, hres⟩ := ih (Qs_sub pr hq mem_pop) (f v (S k).head?) _
      ((mach pr).step c) hsy
      (symOK_pop pr hS k) hb₁ (by rw [e₁]; exact rep_pop pr hrep k _ rfl) (by rw [e₁]; rfl)
    refine ⟨t + 1, d, Seg.cons pr hc hseg, by rw [hin, e₁, apply_inputPos], ?_⟩
    simp only [TM2.stepAux]
    rw [show ((mach pr).step c).output = c.output by rw [e₁]; simp [Action.apply]] at hres
    exact hres
  | load a q ih =>
    intro hq v S c hsy hS hb hrep hst
    have hc : QB pr b c := QB_of_rep pr hrep fun k => by have := hb k; omega
    have e₁ : (mach pr).step c = (⟨0, noop pr, none,
        some (.run q (Qs_sub pr hq mem_load) (a v) false)⟩ :
          Action (nT pr) Bool (St pr)).apply c := by
      rw [step_eq pr c hst]; rfl
    obtain ⟨t, d, hseg, hin, hres⟩ := ih (Qs_sub pr hq mem_load) (a v) S ((mach pr).step c) hsy hS
      (fun k => by have := hb k; simp only [TM2Composition.pushes] at this; omega)
      (by rw [e₁]; exact rep_noop pr hrep _ rfl) (by rw [e₁]; rfl)
    refine ⟨t + 1, d, Seg.cons pr hc hseg, by rw [hin, e₁, apply_inputPos], ?_⟩
    simp only [TM2.stepAux]
    rw [show ((mach pr).step c).output = c.output by rw [e₁]; simp [Action.apply]] at hres
    exact hres
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro hq v S c hsy hS hb hrep hst
    have hc : QB pr b c := QB_of_rep pr hrep fun k => by have := hb k; omega
    cases hfv : f v
    · have e₁ : (mach pr).step c = (⟨0, noop pr, none,
          some (.run q₂ (Qs_sub pr hq mem_branch₂) v false)⟩ :
            Action (nT pr) Bool (St pr)).apply c := by
        rw [step_eq pr c hst]; simp [tr, runTr, hfv]
      obtain ⟨t, d, hseg, hin, hres⟩ := ih₂ (Qs_sub pr hq mem_branch₂) v S ((mach pr).step c)
        (fun x hx => hsy (Or.inr hx))  hS
        (fun k => by have := hb k; simp only [TM2Composition.pushes] at this; omega)
        (by rw [e₁]; exact rep_noop pr hrep _ rfl) (by rw [e₁]; rfl)
      refine ⟨t + 1, d, Seg.cons pr hc hseg, by rw [hin, e₁, apply_inputPos], ?_⟩
      simp only [TM2.stepAux, hfv, Bool.cond_false]
      rw [show ((mach pr).step c).output = c.output by rw [e₁]; simp [Action.apply]] at hres
      exact hres
    · have e₁ : (mach pr).step c = (⟨0, noop pr, none,
          some (.run q₁ (Qs_sub pr hq mem_branch₁) v false)⟩ :
            Action (nT pr) Bool (St pr)).apply c := by
        rw [step_eq pr c hst]; simp [tr, runTr, hfv]
      obtain ⟨t, d, hseg, hin, hres⟩ := ih₁ (Qs_sub pr hq mem_branch₁) v S ((mach pr).step c)
        (fun x hx => hsy (Or.inl hx)) hS
        (fun k => by have := hb k; simp only [TM2Composition.pushes] at this; omega)
        (by rw [e₁]; exact rep_noop pr hrep _ rfl) (by rw [e₁]; rfl)
      refine ⟨t + 1, d, Seg.cons pr hc hseg, by rw [hin, e₁, apply_inputPos], ?_⟩
      simp only [TM2.stepAux, hfv, Bool.cond_true]
      rw [show ((mach pr).step c).output = c.output by rw [e₁]; simp [Action.apply]] at hres
      exact hres
  | goto f =>
    intro hq v S c hsy hS hb hrep hst
    have hc : QB pr b c := QB_of_rep pr hrep fun k => by have := hb k; omega
    have e₁ : (mach pr).step c = (⟨0, noop pr, none,
        some (.run (pr.M (f v)) (Qs_main pr _) v false)⟩ :
          Action (nT pr) Bool (St pr)).apply c := by
      rw [step_eq pr c hst]; rfl
    have hrep₁ := rep_noop pr hrep (⟨0, noop pr, none,
        some (.run (pr.M (f v)) (Qs_main pr _) v false)⟩ : Action (nT pr) Bool (St pr)) rfl
    refine ⟨0 + 1, _, Seg.cons pr hc (Seg.zero pr (QB_of_rep pr (e₁ ▸ hrep₁)
      fun k => by have := hb k; omega)), by rw [e₁, apply_inputPos], Or.inl ⟨f v, rfl, ?_⟩⟩
    rw [e₁]
    exact ⟨rfl, hrep₁, by simp [Action.apply]⟩
  | halt =>
    intro hq v S c hsy hS hb hrep hst
    have hc : QB pr b c := QB_of_rep pr hrep fun k => by have := hb k; omega
    have e₁ : (mach pr).step c = (⟨0, noop pr, some (pr.out v), none⟩ :
          Action (nT pr) Bool (St pr)).apply c := by
      rw [step_eq pr c hst]; rfl
    have hrep₁ := rep_noop pr hrep (⟨0, noop pr, some (pr.out v), none⟩ :
      Action (nT pr) Bool (St pr)) rfl
    refine ⟨0 + 1, _, Seg.cons pr hc (Seg.zero pr (QB_of_rep pr (e₁ ▸ hrep₁)
      fun k => by have := hb k; omega)), by rw [e₁, apply_inputPos], Or.inr ⟨rfl, ?_⟩⟩
    rw [e₁]
    exact ⟨rfl, by simp [Action.apply]⟩

/-! #### Whole runs -/

/-- A step of the multi-stack program to a configuration with stacks of length at most `b`. -/
private def BStep (pr : Prog K Γ Λ σ) (b : ℕ) (x y : TM2.Cfg Γ Λ σ) : Prop :=
  TM2.step pr.M x = some y ∧ ∀ k, (y.stk k).length ≤ b

/-- A bound on the pushes of one step. -/
private def cM (pr : Prog K Γ Λ σ) : ℕ :=
  @Finset.sum Λ ℕ _ (@Finset.univ Λ (Fintype.ofFinite Λ)) fun l => TM2Composition.pushes (pr.M l)

omit [Finite σ] [DecidableEq K] in
private theorem pushes_le_cM (pr : Prog K Γ Λ σ) (l : Λ) :
    TM2Composition.pushes (pr.M l) ≤ cM pr := by
  let _ : Fintype Λ := Fintype.ofFinite Λ
  exact Finset.single_le_sum (f := fun l => TM2Composition.pushes (pr.M l))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)

omit [Finite Λ] [Finite σ] in
private theorem halted_rtg (pr : Prog K Γ Λ σ) {b : ℕ} {x y : TM2.Cfg Γ Λ σ}
    (h : Relation.ReflTransGen (BStep pr b) x y) (hx : x.l = none) : y = x := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z, hxz, -⟩
  · rfl
  · obtain ⟨l, v, S⟩ := x
    subst hx
    simp [BStep, TM2.step] at hxz

omit [Finite Λ] [Finite σ] [DecidableEq K] in
private theorem syms_M_sub (pr : Prog K Γ Λ σ) (l : Λ) : syms (pr.M l) ⊆ G pr :=
  fun _ hx => Or.inl (Set.mem_iUnion.mpr ⟨l, hx⟩)

private theorem sim_run (pr : Prog K Γ Λ σ) {w : List Bool} (b : ℕ) {x y : TM2.Cfg Γ Λ σ}
    (h : Relation.ReflTransGen (BStep pr b) x y) (hy : y.l = none) :
    ∀ (l : Λ) (c : Cfg (nT pr) Bool (St pr) w), x.l = some l → (∀ k, (x.stk k).length ≤ b) →
      SymOK pr x.stk → Rep pr c x.stk →
      c.state = some (.run (pr.M l) (Qs_main pr l) x.var false) →
      ∃ t d, Seg pr (QB pr (b + cM pr)) c t d ∧ d.state = none ∧
        d.output = c.output ++ [pr.out y.var] := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro l c hl
    rw [hy] at hl
    cases hl
  | head hxz hzy ih =>
    rename_i x z
    intro l c hl hb hS hrep hst
    obtain ⟨x, v, S⟩ := x
    simp only at hl
    subst hl
    obtain ⟨hstep, hbz⟩ := hxz
    simp only [TM2.step, Option.some.injEq] at hstep
    subst hstep
    obtain ⟨t, d, hseg, -, hres⟩ := sim_stmt pr (b + cM pr) (pr.M l) (Qs_main pr l) v S c
      (syms_M_sub pr l) hS (fun k => Nat.add_le_add (hb k) (pushes_le_cM pr l)) hrep hst
    rcases hres with ⟨l', hl', hd, hrepd, hout⟩ | ⟨hl', hd, hout⟩
    · obtain ⟨t', d', hseg', hd', hout'⟩ := ih l' d hl' hbz
        (symOK_stepAux pr _ v S (syms_M_sub pr l) hS) hrepd hd
      exact ⟨t + t', d', Seg.trans pr hseg hseg', hd', by rw [hout', hout]⟩
    · have hyz := halted_rtg pr hzy hl'
      subst hyz
      exact ⟨t, d, hseg, hd, hout⟩

/-! #### Loading the input -/

/-- The stacks at the start: the input on the input stack, every other stack empty. -/
private def initStk (pr : Prog K Γ Λ σ) (w : List Bool) : ∀ k, List (Γ k) :=
  Function.update (fun _ => []) pr.k₀ (w.map pr.ι)

omit [Finite Λ] [Finite σ] in
private theorem length_update_nil_le (k₀ : K) (X : List (Γ k₀)) (k : K) :
    (Function.update (fun k => ([] : List (Γ k))) k₀ X k).length ≤ X.length := by
  by_cases hk : k = k₀
  · subst hk; simp
  · rw [Function.update_of_ne hk]; simp

omit [Finite Λ] [Finite σ] in
private theorem length_update_drop_le (k₀ : K) (ι : Bool → Γ k₀) (w : List Bool) (p : ℕ)
    (k : K) : (Function.update (fun k => ([] : List (Γ k))) k₀ ((w.drop p).map ι) k).length ≤
      w.length :=
  (length_update_nil_le k₀ _ k).trans (by simp)

private theorem ld_scan (pr : Prog K Γ Λ σ) (w : List Bool) :
    ∀ (j : ℕ) (c : Cfg (nT pr) Bool (St pr) w), c.state = some .ld →
      c.inputPos.val + j = w.length + 1 → 1 ≤ c.inputPos.val → Rep pr c (fun _ => []) →
      c.output = [] → ∃ d, Seg pr (QB pr w.length) c (j + 1) d ∧ d.state = some .ld2 ∧
        d.inputPos.val = w.length ∧ Rep pr d (fun _ => []) ∧ d.output = [] := by
  intro j
  induction j with
  | zero =>
    intro c hst hp _ hrep hout
    have hc : QB pr w.length c := QB_of_rep pr hrep fun _ => Nat.zero_le _
    have hin : c.inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inr (by omega))
    have e₁ : (mach pr).step c =
        (⟨.neg, noop pr, none, some .ld2⟩ : Action (nT pr) Bool (St pr)).apply c := by
      rw [step_eq pr c hst, hin]; rfl
    have hrep₁ := rep_noop pr hrep (⟨.neg, noop pr, none, some .ld2⟩ :
      Action (nT pr) Bool (St pr)) rfl
    refine ⟨_, Seg.cons pr hc (Seg.zero pr (QB_of_rep pr (e₁ ▸ hrep₁) fun _ => Nat.zero_le _)),
      by rw [e₁]; rfl, ?_, e₁ ▸ hrep₁, by rw [e₁]; simp [Action.apply, hout]⟩
    rw [e₁]
    simp only [Action.apply]
    rw [moveInputPos_neg_of_ne_left _ (fun h => by rw [h] at hp; simp at hp)]
    simp only
    omega
  | succ j ih =>
    intro c hst hp hp1 hrep hout
    have hc : QB pr w.length c := QB_of_rep pr hrep fun _ => Nat.zero_le _
    have hlt : c.inputPos.val - 1 < w.length := by omega
    have hin : c.inputSymbol = some w[c.inputPos.val - 1] :=
      inputSymbolInner _ (by omega) hlt
    have e₁ : (mach pr).step c =
        (⟨.pos, noop pr, none, some .ld⟩ : Action (nT pr) Bool (St pr)).apply c := by
      rw [step_eq pr c hst, hin]; rfl
    have hrep₁ := rep_noop pr hrep (⟨.pos, noop pr, none, some .ld⟩ :
      Action (nT pr) Bool (St pr)) rfl
    have hpos₁ : ((mach pr).step c).inputPos.val = c.inputPos.val + 1 := by
      rw [e₁]
      simp only [Action.apply]
      rw [moveInputPos_pos_of_ne_right _ (by omega)]
    obtain ⟨d, hseg, hd⟩ := ih ((mach pr).step c) (by rw [e₁]; rfl) (by omega) (by omega)
      (e₁ ▸ hrep₁) (by rw [e₁]; simp [Action.apply, hout])
    exact ⟨d, Seg.cons pr hc hseg, hd⟩

private theorem ld_push (pr : Prog K Γ Λ σ) (w : List Bool) :
    ∀ (p : ℕ) (c : Cfg (nT pr) Bool (St pr) w), c.state = some .ld2 → c.inputPos.val = p →
      p ≤ w.length → Rep pr c (Function.update (fun _ => []) pr.k₀ ((w.drop p).map pr.ι)) →
      c.output = [] → ∃ t d, Seg pr (QB pr w.length) c t d ∧
        d.state = some (.run (pr.M pr.l₀) (Qs_main pr _) pr.v₀ false) ∧
        Rep pr d (initStk pr w) ∧ d.output = [] := by
  intro p
  induction p with
  | zero =>
    intro c hst hp _ hrep hout
    have hc : QB pr w.length c :=
      QB_of_rep pr (b := w.length) hrep fun k => length_update_drop_le pr.k₀ pr.ι w 0 k
    have hin : c.inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inl hp)
    have e₁ : (mach pr).step c = (⟨0, noop pr, none,
        some (.run (pr.M pr.l₀) (Qs_main pr _) pr.v₀ false)⟩ :
          Action (nT pr) Bool (St pr)).apply c := by
      rw [step_eq pr c hst, hin]; rfl
    have hrep₁ := rep_noop pr hrep (⟨0, noop pr, none,
        some (.run (pr.M pr.l₀) (Qs_main pr _) pr.v₀ false)⟩ : Action (nT pr) Bool (St pr)) rfl
    rw [List.drop_zero] at hrep₁
    refine ⟨_, _, Seg.cons pr hc (Seg.zero pr (QB_of_rep pr (b := w.length) (e₁ ▸ hrep₁)
      fun k => by simpa using length_update_drop_le pr.k₀ pr.ι w 0 k)), by rw [e₁]; rfl,
      e₁ ▸ hrep₁,
      by rw [e₁]; simp [Action.apply, hout]⟩
  | succ p ih =>
    intro c hst hp hpn hrep hout
    have hc : QB pr w.length c :=
      QB_of_rep pr (b := w.length) hrep fun k => length_update_drop_le pr.k₀ pr.ι w (p + 1) k
    have hlt : p < w.length := by omega
    have hin : c.inputSymbol = some w[p] := inputSymbolInner _ (by omega) hlt
    have e₁ : (mach pr).step c = (⟨0, mvR pr pr.k₀, none, some (.ld3 w[p])⟩ :
          Action (nT pr) Bool (St pr)).apply c := by
      rw [step_eq pr c hst, hin]; rfl
    have hst₁ : ((mach pr).step c).state = some (.ld3 w[p]) := by rw [e₁]; rfl
    have hc₁ : QB pr w.length ((mach pr).step c) := by
      refine QB_of_pos pr (fun t => (Function.update (fun _ => []) pr.k₀
          ((w.drop (p + 1)).map pr.ι) t.1.1).length + if t.1.1 = pr.k₀ then 1 else 0)
        (fun t => by
          rw [e₁, pos_mvR pr hrep pr.k₀ (⟨0, mvR pr pr.k₀, none, some (.ld3 w[p])⟩ :
            Action (nT pr) Bool (St pr)) rfl t]
          split_ifs <;> simp) fun t => ?_
      have := length_update_nil_le pr.k₀ ((w.drop (p + 1)).map pr.ι) t.1.1
      simp only [List.length_map, List.length_drop] at this
      split_ifs <;> omega
    have e₂ : (mach pr).step ((mach pr).step c) = (⟨.neg, wr pr pr.k₀ (pr.ι w[p]), none,
        some .ld2⟩ : Action (nT pr) Bool (St pr)).apply ((mach pr).step c) := by
      rw [step_eq pr _ hst₁]; rfl
    have hrep₂ := rep_push pr hrep pr.k₀ (pr.ι w[p])
      (⟨0, mvR pr pr.k₀, none, some (.ld3 w[p])⟩ : Action (nT pr) Bool (St pr))
      (⟨.neg, wr pr pr.k₀ (pr.ι w[p]), none, some .ld2⟩ : Action (nT pr) Bool (St pr)) rfl rfl
    rw [Function.update_idem, Function.update_self, ← List.map_cons,
      ← List.drop_eq_getElem_cons hlt] at hrep₂
    have hpos₂ : ((mach pr).step ((mach pr).step c)).inputPos.val = p := by
      rw [e₂, e₁]
      simp only [Action.apply, moveInputPos_zero]
      rw [moveInputPos_neg_of_ne_left _ (fun h => by rw [h] at hp; simp at hp)]
      simp only
      omega
    obtain ⟨t, d, hseg, hd⟩ := ih ((mach pr).step ((mach pr).step c)) (by rw [e₂]; rfl) hpos₂
      (by omega) (by rw [e₂, e₁]; exact hrep₂) (by rw [e₂, e₁]; simp [Action.apply, hout])
    exact ⟨t + 1 + 1, d, Seg.cons pr hc (Seg.cons pr hc₁ hseg), hd⟩

private theorem sim_load (pr : Prog K Γ Λ σ) (w : List Bool) :
    ∃ t d, Seg pr (QB pr w.length) ((mach pr).initCfg w) t d ∧
      d.state = some (.run (pr.M pr.l₀) (Qs_main pr _) pr.v₀ false) ∧
      Rep pr d (initStk pr w) ∧ d.output = [] := by
  have hrep₀ : Rep pr ((mach pr).initCfg w) (fun _ => []) :=
    ⟨fun t => by simp [mach, cell_nil], fun t => by simp [mach]⟩
  obtain ⟨d₁, hseg₁, hst₁, hp₁, hrep₁, hout₁⟩ := ld_scan pr w w.length ((mach pr).initCfg w)
    rfl (by simp; omega) (by simp) hrep₀ rfl
  have hrep₁' : Rep pr d₁ (Function.update (fun _ => []) pr.k₀ ((w.drop w.length).map pr.ι)) := by
    simpa using hrep₁
  obtain ⟨t₂, d₂, hseg₂, hd₂⟩ := ld_push pr w w.length d₁ hst₁ hp₁ le_rfl hrep₁' hout₁
  exact ⟨_, d₂, Seg.trans pr hseg₁ hseg₂, hd₂⟩

/-! #### The simulation decides in polynomial space -/

omit [Finite Λ] [Finite σ] [DecidableEq K] in
private theorem poly_le (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree + p.eval 1 := by
  have h1 : p.eval 1 * n ^ p.natDegree + p.eval 1 =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (n ^ p.natDegree + 1) := by
    rw [Polynomial.eval_eq_sum_range (x := 1)]
    simp only [one_pow, mul_one, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  rw [h1, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  have hi : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · simp [Nat.zero_pow hi0]
  · exact (Nat.pow_le_pow_right hn hi).trans (Nat.le_succ _)

private theorem sim_pspace (pr : Prog K Γ Λ σ) (L : List Bool → Bool) (B : Polynomial ℕ)
    (hB : ∀ n, n ≤ B.eval n)
    (h : ∀ w : List Bool, ∃ y : TM2.Cfg Γ Λ σ, Relation.ReflTransGen (BStep pr (B.eval w.length))
      ⟨some pr.l₀, pr.v₀, initStk pr w⟩ y ∧ y.l = none ∧ pr.out y.var = L w) :
    langOf L ∈ Cslib.Turing.MultiTapeTM.Classes.PSPACE := by
  have run : ∀ w : List Bool, ∃ T, ((mach pr).runFrom ((mach pr).initCfg w) T).state = none ∧
      ((mach pr).runFrom ((mach pr).initCfg w) T).output = [L w] ∧
      ∀ n, QB pr (B.eval w.length + cM pr) ((mach pr).runFrom ((mach pr).initCfg w) n) := by
    intro w
    obtain ⟨y, hy, hyl, hyo⟩ := h w
    obtain ⟨t₁, d₁, hseg₁, hst₁, hrep₁, hout₁⟩ := sim_load pr w
    have hb0 : ∀ k, (initStk pr w k).length ≤ B.eval w.length :=
      fun k => (length_update_nil_le _ _ k).trans (by simpa using hB w.length)
    have hsym : SymOK pr (initStk pr w) := by
      intro k γ hγ
      by_cases hk : k = pr.k₀
      · subst hk
        simp only [initStk, Function.update_self, List.mem_map] at hγ
        obtain ⟨b, -, rfl⟩ := hγ
        exact Or.inr ⟨b, rfl⟩
      · simp [initStk, Function.update_of_ne hk] at hγ
    obtain ⟨t₂, d₂, hseg₂, hst₂, hout₂⟩ :=
      sim_run pr (B.eval w.length) hy hyl pr.l₀ d₁ rfl hb0 hsym hrep₁ hst₁
    have hseg := Seg.trans pr (Seg.mono pr (fun c hc => QB_mono pr
      (by have := hB w.length; omega) hc) hseg₁) hseg₂
    refine ⟨t₁ + t₂, by rw [hseg.1]; exact hst₂, by rw [hseg.1, hout₂, hout₁, hyo]; rfl,
      fun n => ?_⟩
    by_cases hn : n ≤ t₁ + t₂
    · exact hseg.2 n hn
    · rw [MultiTapeTM.runFrom_eq_of_halt _ _ (Nat.le_of_not_le hn) (by rw [hseg.1]; exact hst₂)]
      exact hseg.2 _ le_rfl
  choose T hT using run
  have hbd : ∀ n, ∃ M, ∀ w : List Bool, w.length = n → T w ≤ M := fun n => by
    obtain ⟨M, hM⟩ := ((List.finite_length_eq Bool n).image T).bddAbove
    exact ⟨M, fun w hw => hM ⟨w, hw, rfl⟩⟩
  choose tb htb using hbd
  refine Set.mem_iUnion.mpr ⟨B.natDegree, Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mpr
    ⟨nT pr * B.eval 1, nT pr * (B.eval 1 + cM pr + 1), nT pr, St pr, inferInstance, mach pr,
      fun w => ?_, fun w => ?_, tb, fun w => ?_⟩⟩
  · refine ⟨T w, (hT w).1, ?_⟩
    rw [(hT w).2.1]
    simp only [MultiTapeTM.indicator, langOf]
    cases hL : L w <;> simp [hL]
  · rw [Cslib.Turing.MultiTapeTM.runsInSpace_iff_forall_spaceUsed_le]
    intro t
    have hcard : ∀ i, ((mach pr).visitedByTapeHead ((mach pr).initCfg w) t i).card ≤
        B.eval w.length + cM pr + 1 := by
      intro i
      have hsub : (mach pr).visitedByTapeHead ((mach pr).initCfg w) t i ⊆
          Finset.Icc (0 : ℤ) (B.eval w.length + cM pr : ℕ) := by
        intro z hz
        simp only [MultiTapeTM.visitedByTapeHead, Finset.mem_image, Finset.mem_univ,
          true_and] at hz
        obtain ⟨m, rfl⟩ := hz
        exact Finset.mem_Icc.mpr ((hT w).2.2 m i)
      refine (Finset.card_le_card hsub).trans ?_
      rw [Int.card_Icc]
      omega
    calc (mach pr).spaceUsed ((mach pr).initCfg w) t
        ≤ ∑ _i : Fin (nT pr), (B.eval w.length + cM pr + 1) :=
          Finset.sum_le_sum fun i _ => hcard i
      _ = nT pr * (B.eval w.length + cM pr + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ nT pr * B.eval 1 * w.length ^ B.natDegree + nT pr * (B.eval 1 + cM pr + 1) := by
          have := poly_le B w.length
          have h2 := Nat.mul_le_mul_left (nT pr) (Nat.add_le_add_right
            (Nat.add_le_add_right this (cM pr)) 1)
          refine h2.trans (le_of_eq ?_)
          ring
  · refine MultiTapeTM.runsInTime_of_halted ?_
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (htb _ w rfl) (hT w).1]
    exact (hT w).1

end Sim

/-! ### Binary counters -/

section Counter

/-- The value of a little-endian binary word. -/
private def valL : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * valL l

/-- Binary increment of a little-endian word, wrapping around to zero. -/
private def incL : List Bool → List Bool
  | [] => []
  | false :: l => true :: l
  | true :: l => false :: incL l

private theorem length_incL (l : List Bool) : (incL l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [incL, ih]

private theorem valL_lt (l : List Bool) : valL l < 2 ^ l.length := by
  induction l with
  | nil => simp [valL]
  | cons b l ih => cases b <;> simp [valL, pow_succ] <;> omega

private theorem valL_incL (l : List Bool) (h : false ∈ l) : valL (incL l) = valL l + 1 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    cases b with
    | false => simp [incL, valL]; omega
    | true =>
      simp only [List.mem_cons, Bool.false_eq_true, false_or] at h
      simp [incL, valL, ih h]
      omega

private theorem incL_of_all (l : List Bool) (h : false ∉ l) :
    incL l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b with
    | false => simp at h
    | true =>
      simp only [List.mem_cons, Bool.false_eq_true, false_or] at h
      simp [incL, ih h, List.replicate_succ]

private theorem valL_of_all (l : List Bool) (h : false ∉ l) : valL l + 1 = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b with
    | false => simp at h
    | true =>
      simp only [List.mem_cons, Bool.false_eq_true, false_or] at h
      simp only [valL, Bool.toNat_true, List.length_cons, pow_succ]
      have := ih h
      omega

private theorem valL_append (l : List Bool) (b : Bool) :
    valL (l ++ [b]) = valL l + b.toNat * 2 ^ l.length := by
  induction l with
  | nil => simp [valL]
  | cons a l ih => simp [valL, ih, pow_succ]; ring

private theorem valL_replicate_false (n : ℕ) : valL (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, valL, ih]

private theorem valL_replicate_true (n : ℕ) : valL (List.replicate n true) + 1 = 2 ^ n := by
  simpa using valL_of_all (List.replicate n true) (by simp)

private theorem valL_inj : ∀ {l₁ l₂ : List Bool}, l₁.length = l₂.length →
    valL l₁ = valL l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | a :: l₁, b :: l₂, hl, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [valL] at hv
    have hab : a = b := by
      cases a <;> cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] at hv <;>
        first | rfl | omega
    subst hab
    rw [valL_inj hl (by omega)]

/-- The top bit of a word of length `m + 2` decides whether its value reaches `2 ^ (m + 1)`. -/
private theorem getLast_eq (c : List Bool) (m : ℕ) (hc : c.length = m + 2) :
    c.getLast (List.ne_nil_of_length_pos (by omega)) = decide (2 ^ (m + 1) ≤ valL c) := by
  have hne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hsplit := List.dropLast_append_getLast hne
  have hlen : c.dropLast.length = m + 1 := by simp [hc]
  have hv := valL_append c.dropLast (c.getLast hne)
  rw [hsplit, hlen] at hv
  have hlt := valL_lt c.dropLast
  rw [hlen] at hlt
  cases hb : c.getLast hne <;> simp [hb] at hv ⊢ <;> omega

/-- The part of an increment before moving the carried zeros back: the new tail and the number of
zeros carried. -/
private def incRes : List Bool → List Bool × ℕ
  | [] => ([], 0)
  | false :: l => (true :: l, 0)
  | true :: l => ((incRes l).1, (incRes l).2 + 1)

private theorem incRes_spec (l : List Bool) :
    List.replicate (incRes l).2 false ++ (incRes l).1 = incL l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [incRes, incL, List.replicate_succ, ih]

private theorem incRes_length (l : List Bool) : (incRes l).2 + (incRes l).1.length = l.length := by
  have := congrArg List.length (incRes_spec l)
  simp only [List.length_append, List.length_replicate, length_incL] at this
  exact this

variable (m : ℕ) (A : List Bool → Bool)

/-- The number of accepted words of length `m` with value below `j`. -/
private def cntBelow (j : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin m → Bool => valL (List.ofFn f) < j ∧ A (List.ofFn f)).card

private theorem cntBelow_zero : cntBelow m A 0 = 0 := by
  simp [cntBelow]

private theorem cntBelow_succ (r : List Bool) (hr : r.length = m) :
    cntBelow m A (valL r + 1) = cntBelow m A (valL r) + if A r then 1 else 0 := by
  classical
  unfold cntBelow
  have hsplit : (Finset.univ.filter fun f : Fin m → Bool =>
      valL (List.ofFn f) < valL r + 1 ∧ A (List.ofFn f)) =
      (Finset.univ.filter fun f : Fin m → Bool => valL (List.ofFn f) < valL r ∧
        A (List.ofFn f)) ∪
      (Finset.univ.filter fun f : Fin m → Bool => List.ofFn f = r ∧ A r) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
      · exact Or.inl ⟨h, h2⟩
      · have e := valL_inj (by simp [hr]) h
        exact Or.inr ⟨e, e ▸ h2⟩
    · rintro (⟨h1, h2⟩ | ⟨e, h2⟩)
      · exact ⟨by omega, h2⟩
      · subst e; exact ⟨by omega, h2⟩
  rw [hsplit, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with hA
    · rw [Finset.card_eq_one]
      refine ⟨fun i => r.get (i.cast hr.symm), ?_⟩
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hA, and_true,
        Finset.mem_singleton]
      constructor
      · rintro rfl; funext i; simp
      · rintro rfl; apply List.ext_get (by simp [hr]); intro n h1 h2; simp
    · simp [hA]
  · rw [Finset.disjoint_filter]
    rintro f - ⟨h1, -⟩ ⟨e, -⟩
    rw [e] at h1
    omega

private theorem cntBelow_top :
    cntBelow m A (2 ^ m) = Set.ncard {f : Fin m → Bool | A (List.ofFn f) = true} := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  unfold cntBelow
  congr 1
  ext f
  have := valL_lt (List.ofFn f)
  simp only [List.length_ofFn] at this
  simp [this]

end Counter

/-! ### The enumeration program -/

section Outer

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The auxiliary stacks: the input, the random string, the counter and a scratch stack. -/
private inductive AK | X | Rnd | Cnt | T1
  deriving DecidableEq

private instance : Fintype AK where
  elems := ⟨↑[AK.X, .Rnd, .Cnt, .T1], by decide⟩
  complete := fun a => by cases a <;> decide

/-- Which counter an increment acts on: the acceptance counter (twice) or the random string. -/
private inductive W | c1 | c2 | r
  deriving DecidableEq

private instance : Fintype W where
  elems := ⟨↑[W.c1, .c2, .r], by decide⟩
  complete := fun a => by cases a <;> decide

private inductive OL
  | pMove | pLoad | pOut | m1 | m2 | m3 | m4 | m5
  | incA (w : W) | incB (w : W) | incBo (w : W) | fin
  deriving DecidableEq

private def OL.code : OL → Fin 9 ⊕ (Fin 3 × W)
  | .pMove => .inl 0
  | .pLoad => .inl 1
  | .pOut => .inl 2
  | .m1 => .inl 3
  | .m2 => .inl 4
  | .m3 => .inl 5
  | .m4 => .inl 6
  | .m5 => .inl 7
  | .fin => .inl 8
  | .incA w => .inr (0, w)
  | .incB w => .inr (1, w)
  | .incBo w => .inr (2, w)

private instance : Finite OL :=
  Finite.of_injective OL.code (by intro a b h; cases a <;> cases b <;> simp_all [OL.code])

variable (R P : FinTM2)

private abbrev OK := R.K ⊕ P.K ⊕ AK

@[reducible] private def OΓ : OK R P → Type
  | .inl k => R.Γ k
  | .inr (.inl k) => P.Γ k
  | .inr (.inr _) => Bool

private abbrev OΛ := R.Λ ⊕ P.Λ ⊕ OL

private abbrev Oσ := R.σ × P.σ × Option Bool × Bool

private abbrev aux (a : AK) : OK R P := .inr (.inr a)

private abbrev lb (l : OL) : OΛ R P := .inr (.inr l)

private def setReg (v : Oσ R P) (o : Option Bool) : Oσ R P := (v.1, v.2.1, o, v.2.2.2)

private def liftR : TM2.Stmt R.Γ R.Λ R.σ → TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftR q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftR q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftR q)
  | .load a q => .load (fun s => (a s.1, s.2)) (liftR q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftR q₁) (liftR q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => lb R P .m5)

private def liftP : TM2.Stmt P.Γ P.Λ P.σ → TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (liftP q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftP q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftP q)
  | .load a q => .load (fun s => (s.1, a s.2.1, s.2.2)) (liftP q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (liftP q₁) (liftP q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .goto (fun _ => lb R P .pOut)

private def wStk : W → AK
  | .c1 => .Cnt
  | .c2 => .Cnt
  | .r => .Rnd

private def wNext : W → OL
  | .c1 => .incA .c2
  | .c2 => .incA .r
  | .r => .m1

private def wNextO : W → OL
  | .c1 => .incA .c2
  | .c2 => .incA .r
  | .r => .fin

/-- Pop an auxiliary stack into the register. -/
private def popA (a : AK) (q : TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)) :
    TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P) :=
  .pop (aux R P a) (fun v o => setReg R P v o) q

private def pushA (a : AK) (f : Oσ R P → Bool) (q : TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)) :
    TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P) :=
  .push (aux R P a) f q

private def isNone (v : Oσ R P) : Bool := v.2.2.1.isNone

private def regB (v : Oσ R P) : Bool := v.2.2.1.getD false

private def go (l : OL) : TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P) := .goto fun _ => lb R P l

/-- Push a list of symbols on a stack of `R`, last element first. -/
private def pushRs (eRi : R.Γ R.k₀ ≃ Bool) :
    List (Oσ R P → Bool) → TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P) →
      TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)
  | [], q => q
  | f :: fs, q => .push (.inl R.k₀) (fun v => eRi.symm (f v)) (pushRs eRi fs q)

private def pushPs (ePi : P.Γ P.k₀ ≃ Bool) :
    List (Oσ R P → Bool) → TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P) →
      TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)
  | [], q => q
  | f :: fs, q => .push (.inr (.inl P.k₀)) (fun v => ePi.symm (f v)) (pushPs ePi fs q)

private def prog (eRi : R.Γ R.k₀ ≃ Bool) (eRo : R.Γ R.k₁ ≃ Bool) (ePi : P.Γ P.k₀ ≃ Bool) :
    OΛ R P → TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)
  | .inl l => liftR R P (R.m l)
  | .inr (.inl l) => liftP R P (P.m l)
  | .inr (.inr .pMove) => popA R P .X (.branch (isNone R P)
      (pushA R P .Cnt (fun _ => false) (pushA R P .Cnt (fun _ => false) (go R P .pLoad)))
      (pushA R P .T1 (regB R P) (go R P .pMove)))
  | .inr (.inr .pLoad) => popA R P .T1 (.branch (isNone R P)
      (.goto fun _ => .inr (.inl P.main))
      (pushPs R P ePi [fun _ => false, regB R P, fun _ => true]
        (pushA R P .X (regB R P) (go R P .pLoad))))
  | .inr (.inr .pOut) => .pop (.inr (.inl P.k₁)) (fun v o => setReg R P v (o.map fun _ => true))
      (.branch (isNone R P) (go R P .m1)
        (.pop (.inr (.inl P.k₁)) (fun v _ => v) (.pop (.inr (.inl P.k₁)) (fun v _ => v)
          (pushA R P .Rnd (fun _ => false) (pushA R P .Cnt (fun _ => true) (go R P .pOut))))))
  | .inr (.inr .m1) => popA R P .Rnd (.branch (isNone R P) (go R P .m2)
      (pushA R P .T1 (regB R P) (go R P .m1)))
  | .inr (.inr .m2) => popA R P .T1 (.branch (isNone R P)
      (pushRs R P eRi [fun _ => false] (go R P .m3))
      (pushRs R P eRi [fun _ => false, regB R P, fun _ => true]
        (pushA R P .Rnd (regB R P) (go R P .m2))))
  | .inr (.inr .m3) => popA R P .X (.branch (isNone R P) (go R P .m4)
      (pushA R P .T1 (regB R P) (go R P .m3)))
  | .inr (.inr .m4) => popA R P .T1 (.branch (isNone R P)
      (.goto fun _ => .inl R.main)
      (pushRs R P eRi [fun _ => false, fun _ => true, regB R P, fun _ => true, fun _ => true,
          fun _ => true] (pushA R P .X (regB R P) (go R P .m4))))
  | .inr (.inr .m5) => .pop (.inl R.k₁) (fun v o => setReg R P v (o.map eRo))
      (.branch (fun v => v.2.2.1 == some true) (go R P (.incA .c1)) (go R P (.incA .r)))
  | .inr (.inr (.incA w)) => popA R P (wStk w) (.branch (isNone R P) (go R P (.incBo w))
      (.branch (regB R P) (pushA R P .T1 (fun _ => false) (go R P (.incA w)))
        (pushA R P (wStk w) (fun _ => true) (go R P (.incB w)))))
  | .inr (.inr (.incB w)) => popA R P .T1 (.branch (isNone R P) (go R P (wNext w))
      (pushA R P (wStk w) (fun _ => false) (go R P (.incB w))))
  | .inr (.inr (.incBo w)) => popA R P .T1 (.branch (isNone R P) (go R P (wNextO w))
      (pushA R P (wStk w) (fun _ => false) (go R P (.incBo w))))
  | .inr (.inr .fin) => popA R P .Cnt (.branch (isNone R P) .halt
      (.load (fun v => (v.1, v.2.1, v.2.2.1, regB R P v)) (go R P .fin)))

/-! #### Stacks of the enumeration program -/

variable {R P}

private structure Stk (R P : FinTM2) where
  sr : ∀ k, List (R.Γ k)
  sp : ∀ k, List (P.Γ k)
  x : List Bool
  r : List Bool
  c : List Bool
  t : List Bool

private def Stk.f (s : Stk R P) : ∀ k : OK R P, List (OΓ R P k)
  | .inl k => s.sr k
  | .inr (.inl k) => s.sp k
  | .inr (.inr .X) => s.x
  | .inr (.inr .Rnd) => s.r
  | .inr (.inr .Cnt) => s.c
  | .inr (.inr .T1) => s.t

private def Stk.get (s : Stk R P) : AK → List Bool
  | .X => s.x
  | .Rnd => s.r
  | .Cnt => s.c
  | .T1 => s.t

private def Stk.set (s : Stk R P) : AK → List Bool → Stk R P
  | .X, l => { s with x := l }
  | .Rnd, l => { s with r := l }
  | .Cnt, l => { s with c := l }
  | .T1, l => { s with t := l }

private theorem Stk.f_aux (s : Stk R P) (a : AK) : s.f (aux R P a) = s.get a := by
  cases a <;> rfl

@[simp] private theorem Stk.get_set_self (s : Stk R P) (a : AK) (l : List Bool) :
    (s.set a l).get a = l := by
  cases a <;> rfl

@[simp] private theorem Stk.get_set_ne (s : Stk R P) {a b : AK} (h : b ≠ a) (l : List Bool) :
    (s.set a l).get b = s.get b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

@[simp] private theorem Stk.set_set_self (s : Stk R P) (a : AK) (l l' : List Bool) :
    (s.set a l).set a l' = s.set a l' := by
  cases a <;> rfl

private theorem Stk.set_comm (s : Stk R P) {a b : AK} (h : a ≠ b) (l l' : List Bool) :
    (s.set a l).set b l' = (s.set b l').set a l := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

@[simp] private theorem Stk.set_get (s : Stk R P) (a : AK) : s.set a (s.get a) = s := by
  cases a <;> rfl

@[simp] private theorem Stk.sr_set (s : Stk R P) (a : AK) (l : List Bool) :
    (s.set a l).sr = s.sr := by
  cases a <;> rfl

@[simp] private theorem Stk.sp_set (s : Stk R P) (a : AK) (l : List Bool) :
    (s.set a l).sp = s.sp := by
  cases a <;> rfl

private theorem Stk.upd_aux (s : Stk R P) (a : AK) (l : List Bool) :
    Function.update s.f (aux R P a) l = (s.set a l).f := by
  funext k
  rcases k with k | k | b
  · rw [Function.update_of_ne (by simp)]; cases a <;> rfl
  · rw [Function.update_of_ne (by simp)]; cases a <;> rfl
  · by_cases h : b = a
    · subst h; rw [Function.update_self]; cases b <;> rfl
    · rw [Function.update_of_ne (by simpa using h)]
      cases a <;> cases b <;> first | rfl | exact absurd rfl h

private theorem Stk.upd_R (s : Stk R P) (k : R.K) (l : List (R.Γ k)) :
    Function.update s.f (.inl k) l = ({ s with sr := Function.update s.sr k l } : Stk R P).f := by
  funext k'
  rcases k' with k' | k' | b
  · by_cases h : k' = k
    · subst h; simp [Stk.f]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [Stk.f, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; cases b <;> rfl

private theorem Stk.upd_P (s : Stk R P) (k : P.K) (l : List (P.Γ k)) :
    Function.update s.f (.inr (.inl k)) l =
      ({ s with sp := Function.update s.sp k l } : Stk R P).f := by
  funext k'
  rcases k' with k' | k' | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [Stk.f]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [Stk.f, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases b <;> rfl

/-- Every stack has length at most `b`. -/
private def Stk.Bnd (b : ℕ) (s : Stk R P) : Prop :=
  (∀ k, (s.sr k).length ≤ b) ∧ (∀ k, (s.sp k).length ≤ b) ∧ ∀ a, (s.get a).length ≤ b

private theorem Stk.bnd_f {b : ℕ} {s : Stk R P} (h : s.Bnd b) : ∀ k, (s.f k).length ≤ b := by
  rintro (k | k | a)
  · exact h.1 k
  · exact h.2.1 k
  · rw [Stk.f_aux]; exact h.2.2 a

private theorem Stk.bnd_set {b : ℕ} {s : Stk R P} (h : s.Bnd b) (a : AK) {l : List Bool}
    (hl : l.length ≤ b) : (s.set a l).Bnd b := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, fun a' => ?_⟩
  by_cases ha : a' = a
  · subst ha; simpa using hl
  · rw [Stk.get_set_ne _ ha]; exact h.2.2 a'

variable (eRi : R.Γ R.k₀ ≃ Bool) (eRo : R.Γ R.k₁ ≃ Bool) (ePi : P.Γ P.k₀ ≃ Bool)

/-- The program as a simulator input. -/
private def oprog : Prog (OK R P) (OΓ R P) (OΛ R P) (Oσ R P) where
  M := prog R P eRi eRo ePi
  l₀ := lb R P .pMove
  v₀ := (R.initialState, P.initialState, none, false)
  k₀ := aux R P .X
  ι := id
  out := fun v => v.2.2.2

private def ocfg (l : OL) (vr : R.σ) (vp : P.σ) (o : Option Bool) (an : Bool) (s : Stk R P) :
    TM2.Cfg (OΓ R P) (OΛ R P) (Oσ R P) :=
  ⟨some (lb R P l), (vr, vp, o, an), s.f⟩

private abbrev OStep (b : ℕ) := BStep (oprog eRi eRo ePi) b

private theorem ostep (b : ℕ) {l : OΛ R P} {v : Oσ R P} {s : Stk R P}
    {c : TM2.Cfg (OΓ R P) (OΛ R P) (Oσ R P)}
    (h : TM2.stepAux (prog R P eRi eRo ePi l) v s.f = c) (hb : ∀ k, (c.stk k).length ≤ b) :
    OStep eRi eRo ePi b ⟨some l, v, s.f⟩ c :=
  ⟨by rw [← h]; rfl, hb⟩

private theorem stepAux_popA (a : AK) (q : TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)) (v : Oσ R P)
    (s : Stk R P) : TM2.stepAux (popA R P a q) v s.f =
      TM2.stepAux q (setReg R P v (s.get a).head?) (s.set a (s.get a).tail).f := by
  simp only [popA, TM2.stepAux, Stk.f_aux, Stk.upd_aux]

private theorem stepAux_pushA (a : AK) (g : Oσ R P → Bool)
    (q : TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)) (v : Oσ R P) (s : Stk R P) :
    TM2.stepAux (pushA R P a g q) v s.f = TM2.stepAux q v (s.set a (g v :: s.get a)).f := by
  simp only [pushA, TM2.stepAux, Stk.f_aux, Stk.upd_aux]

private theorem stepAux_go (l : OL) (v : Oσ R P) (S : ∀ k, List (OΓ R P k)) :
    TM2.stepAux (go R P l) v S = ⟨some (lb R P l), v, S⟩ := rfl

@[simp] private theorem setReg_setReg (v : Oσ R P) (o o' : Option Bool) :
    setReg R P (setReg R P v o) o' = setReg R P v o' := rfl

/-- Moving one auxiliary stack onto another, one symbol per step, through a bit map `φ`. -/
private theorem move_loop (b : ℕ) {self : OL} {A B : AK} (hAB : A ≠ B)
    {ex : TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)} {g : Oσ R P → Bool} (φ : Bool → Bool)
    (hg : ∀ (vr : R.σ) (vp : P.σ) (x an : Bool), g (vr, vp, some x, an) = φ x)
    (hp : prog R P eRi eRo ePi (lb R P self) =
      popA R P A (.branch (isNone R P) ex (pushA R P B g (go R P self)))) :
    ∀ (xs : List Bool) (s : Stk R P) (vr : R.σ) (vp : P.σ) (o : Option Bool) (an : Bool),
      s.get A = xs → s.Bnd b → xs.length + (s.get B).length ≤ b →
      ∃ o', Relation.ReflTransGen (OStep eRi eRo ePi b) (ocfg self vr vp o an s)
        (ocfg self vr vp o' an ((s.set A []).set B ((xs.map φ).reverse ++ s.get B))) := by
  intro xs
  induction xs with
  | nil =>
    intro s vr vp o an hA _ _
    refine ⟨o, ?_⟩
    rw [List.map_nil, List.reverse_nil, List.nil_append, ← hA, Stk.set_get, Stk.set_get]
  | cons x xs ih =>
    intro s vr vp o an hA hs hb
    have hs₁ : ((s.set A xs).set B (φ x :: s.get B)).Bnd b := by
      refine Stk.bnd_set (Stk.bnd_set hs A (by simp at hb; omega)) B ?_
      simp at hb ⊢; omega
    obtain ⟨o', h⟩ := ih ((s.set A xs).set B (φ x :: s.get B)) vr vp (some x) an
      (by rw [Stk.get_set_ne _ hAB, Stk.get_set_self]) hs₁
      (by rw [Stk.get_set_self]; simp at hb ⊢; omega)
    refine ⟨o', Relation.ReflTransGen.head (ostep eRi eRo ePi b
      (c := ocfg self vr vp (some x) an ((s.set A xs).set B (φ x :: s.get B))) ?_
      (Stk.bnd_f hs₁)) ?_⟩
    · rw [hp, stepAux_popA, hA]
      simp only [List.head?_cons, List.tail_cons, TM2.stepAux, isNone, setReg,
        Option.isNone_some, Bool.cond_false]
      rw [stepAux_pushA, Stk.get_set_ne _ hAB.symm, hg]
      rfl
    · convert h using 2
      rw [Stk.get_set_self, Stk.set_comm _ hAB.symm, Stk.set_set_self, Stk.set_comm _ hAB,
        Stk.set_set_self]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [Stk.set_comm _ hAB.symm]

/-- Popping an empty auxiliary stack runs the exit branch. -/
private theorem pop_empty {self : OL} {A : AK} {ex q : TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)}
    (hp : prog R P eRi eRo ePi (lb R P self) = popA R P A (.branch (isNone R P) ex q))
    (v : Oσ R P) (s : Stk R P) (h : s.get A = []) :
    TM2.stepAux (prog R P eRi eRo ePi (lb R P self)) v s.f =
      TM2.stepAux ex (setReg R P v none) s.f := by
  rw [hp, stepAux_popA, h]
  simp only [List.head?_nil, List.tail_nil, TM2.stepAux, isNone, setReg, Option.isNone_none,
    Bool.cond_true]
  rw [← h, Stk.set_get]

private def Stk.setR (s : Stk R P) (k : R.K) (l : List (R.Γ k)) : Stk R P :=
  { s with sr := Function.update s.sr k l }

private def Stk.setP (s : Stk R P) (k : P.K) (l : List (P.Γ k)) : Stk R P :=
  { s with sp := Function.update s.sp k l }

private theorem stepAux_pushPs (fs : List (Oσ R P → Bool))
    (q : TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)) (v : Oσ R P) (s : Stk R P) :
    TM2.stepAux (pushPs R P ePi fs q) v s.f = TM2.stepAux q v
      (s.setP P.k₀ ((fs.map fun g => ePi.symm (g v)).reverse ++ s.sp P.k₀)).f := by
  induction fs generalizing s with
  | nil => simp [pushPs, Stk.setP]
  | cons g fs ih =>
    simp only [pushPs, TM2.stepAux]
    rw [show s.f (.inr (.inl P.k₀)) = s.sp P.k₀ from rfl, Stk.upd_P]
    rw [show ({ s with sp := Function.update s.sp P.k₀ (ePi.symm (g v) :: s.sp P.k₀) } :
      Stk R P) = s.setP P.k₀ (ePi.symm (g v) :: s.sp P.k₀) from rfl, ih]
    simp [Stk.setP]

private theorem stepAux_pushRs (fs : List (Oσ R P → Bool))
    (q : TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)) (v : Oσ R P) (s : Stk R P) :
    TM2.stepAux (pushRs R P eRi fs q) v s.f = TM2.stepAux q v
      (s.setR R.k₀ ((fs.map fun g => eRi.symm (g v)).reverse ++ s.sr R.k₀)).f := by
  induction fs generalizing s with
  | nil => simp [pushRs, Stk.setR]
  | cons g fs ih =>
    simp only [pushRs, TM2.stepAux]
    rw [show s.f (.inl R.k₀) = s.sr R.k₀ from rfl, Stk.upd_R]
    rw [show ({ s with sr := Function.update s.sr R.k₀ (eRi.symm (g v) :: s.sr R.k₀) } :
      Stk R P) = s.setR R.k₀ (eRi.symm (g v) :: s.sr R.k₀) from rfl, ih]
    simp [Stk.setR]

private theorem iter_loop (b : ℕ) (self : OL) (vr : R.σ) (vp : P.σ) (an : Bool)
    (F : ℕ → Stk R P) (os : ℕ → Option Bool) :
    ∀ n : ℕ, (∀ i < n, TM2.stepAux (prog R P eRi eRo ePi (lb R P self)) (vr, vp, os i, an)
        (F i).f = ocfg self vr vp (os (i + 1)) an (F (i + 1))) →
      (∀ i ≤ n, (F i).Bnd b) →
      Relation.ReflTransGen (OStep eRi eRo ePi b) (ocfg self vr vp (os 0) an (F 0))
        (ocfg self vr vp (os n) an (F n)) := by
  intro n
  induction n with
  | zero => exact fun _ _ => Relation.ReflTransGen.refl
  | succ n ih =>
    intro hs hb
    exact (ih (fun i hi => hs i (by omega)) (fun i hi => hb i (by omega))).tail
      (ostep eRi eRo ePi b (hs n (by omega)) (Stk.bnd_f (hb (n + 1) le_rfl)))

@[simp] private theorem Stk.get_setP (s : Stk R P) (k : P.K) (l : List (P.Γ k)) (a : AK) :
    (s.setP k l).get a = s.get a := by
  cases a <;> rfl

@[simp] private theorem Stk.get_setR (s : Stk R P) (k : R.K) (l : List (R.Γ k)) (a : AK) :
    (s.setR k l).get a = s.get a := by
  cases a <;> rfl

private theorem Stk.bnd_setP {b : ℕ} {s : Stk R P} (h : s.Bnd b) (k : P.K) {l : List (P.Γ k)}
    (hl : l.length ≤ b) : (s.setP k l).Bnd b := by
  refine ⟨h.1, fun k' => ?_, fun a => by rw [Stk.get_setP]; exact h.2.2 a⟩
  by_cases hk : k' = k
  · subst hk; simpa [Stk.setP] using hl
  · simpa [Stk.setP, Function.update_of_ne hk] using h.2.1 k'

private theorem Stk.bnd_setR {b : ℕ} {s : Stk R P} (h : s.Bnd b) (k : R.K) {l : List (R.Γ k)}
    (hl : l.length ≤ b) : (s.setR k l).Bnd b := by
  refine ⟨fun k' => ?_, h.2.1, fun a => by rw [Stk.get_setR]; exact h.2.2 a⟩
  by_cases hk : k' = k
  · subst hk; simpa [Stk.setR] using hl
  · simpa [Stk.setR, Function.update_of_ne hk] using h.1 k'

private theorem Stk.ext' {s₁ s₂ : Stk R P} (h1 : s₁.sr = s₂.sr) (h2 : s₁.sp = s₂.sp)
    (h3 : ∀ a, s₁.get a = s₂.get a) : s₁ = s₂ := by
  cases s₁; cases s₂
  have hx := h3 .X; have hr := h3 .Rnd; have hc := h3 .Cnt; have ht := h3 .T1
  simp_all [Stk.get]

private theorem Stk.get_set (s : Stk R P) (a a' : AK) (l : List Bool) :
    (s.set a l).get a' = if a' = a then l else s.get a' := by
  split_ifs with h
  · subst h; exact Stk.get_set_self _ _ _
  · exact Stk.get_set_ne _ h _

@[simp] private theorem Stk.sr_setR (s : Stk R P) (k : R.K) (l : List (R.Γ k)) :
    (s.setR k l).sr = Function.update s.sr k l := rfl

@[simp] private theorem Stk.sp_setR (s : Stk R P) (k : R.K) (l : List (R.Γ k)) :
    (s.setR k l).sp = s.sp := rfl

@[simp] private theorem Stk.sr_setP (s : Stk R P) (k : P.K) (l : List (P.Γ k)) :
    (s.setP k l).sr = s.sr := rfl

@[simp] private theorem Stk.sp_setP (s : Stk R P) (k : P.K) (l : List (P.Γ k)) :
    (s.setP k l).sp = Function.update s.sp k l := rfl

/-- The encoding of one input bit for the size machine. -/
private def encP (c : Bool) : List (P.Γ P.k₀) := [ePi.symm true, ePi.symm c, ePi.symm false]

private def pLoadF (s : Stk R P) (ts : List Bool) (i : ℕ) : Stk R P :=
  ((s.set .T1 (ts.drop i)).set .X ((ts.take i).reverse ++ s.x)).setP P.k₀
    (((ts.take i).reverse.flatMap (encP ePi)) ++ s.sp P.k₀)

private theorem pload_loop (b : ℕ) (ts : List Bool) (s : Stk R P) (vr : R.σ) (vp : P.σ)
    (o : Option Bool) (an : Bool) (hT : s.t = ts) (hs : s.Bnd b)
    (h1 : ts.length + s.x.length ≤ b) (h2 : 3 * ts.length + (s.sp P.k₀).length ≤ b) :
    ∃ o', Relation.ReflTransGen (OStep eRi eRo ePi b) (ocfg .pLoad vr vp o an s)
      (ocfg .pLoad vr vp o' an (pLoadF ePi s ts ts.length)) := by
  have h0 : pLoadF ePi s ts 0 = s := by
    cases s; subst hT; simp [pLoadF, Stk.set, Stk.setP]
  have key := iter_loop eRi eRo ePi b .pLoad vr vp an (pLoadF ePi s ts)
    (fun i => if i = 0 then o else ts[i - 1]?) ts.length ?_ ?_
  · rw [h0] at key
    exact ⟨_, key⟩
  · intro i hi
    have hd : ts.drop i = ts[i] :: ts.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hg : (pLoadF ePi s ts i).get .T1 = ts.drop i := by simp [pLoadF]
    simp only [prog]
    rw [stepAux_popA, hg, hd]
    simp only [List.head?_cons, List.tail_cons, TM2.stepAux, isNone, setReg,
      Option.isNone_some, Bool.cond_false]
    rw [stepAux_pushPs, stepAux_pushA, stepAux_go]
    simp only [ocfg, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      List.getElem?_eq_getElem hi]
    congr 2
    have ht : (ts.take (i + 1)).reverse = ts[i] :: (ts.take i).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp
    cases s
    simp only [pLoadF, Stk.set, Stk.setP, Stk.get, ht, Function.update_idem,
      Function.update_self, Stk.mk.injEq, true_and, and_true]
    refine ⟨?_, rfl⟩
    congr 1
  · intro i hi
    refine Stk.bnd_setP (Stk.bnd_set (Stk.bnd_set hs _ ?_) _ ?_) _ ?_
    · have := hs.2.2 .T1; simp only [Stk.get] at this; simp; omega
    · simp; omega
    · simp [encP]; omega

private def rLoadF (Y : AK) (enc : Bool → List Bool) (s : Stk R P) (ts : List Bool) (i : ℕ) :
    Stk R P :=
  ((s.set .T1 (ts.drop i)).set Y ((ts.take i).reverse ++ s.get Y)).setR R.k₀
    (((ts.take i).reverse.flatMap fun c => (enc c).map eRi.symm) ++ s.sr R.k₀)

/-- Moving the scratch stack onto `Y` while pushing an encoding of each bit on `R`'s input. -/
private theorem rload_loop (b : ℕ) {self : OL} {Y : AK} (hY : Y ≠ .T1)
    {ex : TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)} {gs : List (Oσ R P → Bool)}
    (enc : Bool → List Bool)
    (hp : prog R P eRi eRo ePi (lb R P self) = popA R P .T1 (.branch (isNone R P) ex
      (pushRs R P eRi gs (pushA R P Y (regB R P) (go R P self)))))
    (hgs : ∀ (c : Bool) (vr : R.σ) (vp : P.σ) (an : Bool),
      (gs.map fun g => eRi.symm (g (vr, vp, some c, an))).reverse = (enc c).map eRi.symm)
    (hlen : ∀ c, (enc c).length = gs.length)
    (ts : List Bool) (s : Stk R P) (vr : R.σ) (vp : P.σ) (o : Option Bool) (an : Bool)
    (hT : s.t = ts) (hs : s.Bnd b) (h1 : ts.length + (s.get Y).length ≤ b)
    (h2 : gs.length * ts.length + (s.sr R.k₀).length ≤ b) :
    ∃ o', Relation.ReflTransGen (OStep eRi eRo ePi b) (ocfg self vr vp o an s)
      (ocfg self vr vp o' an (rLoadF eRi Y enc s ts ts.length)) := by
  have h0 : rLoadF eRi Y enc s ts 0 = s := by
    subst hT
    simp only [rLoadF, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append,
      List.flatMap_nil]
    apply Stk.ext'
    · simp
    · simp
    · intro a; simp only [Stk.get_setR, Stk.get_set]; split_ifs <;> simp_all [Stk.get]
  have key := iter_loop eRi eRo ePi b self vr vp an (rLoadF eRi Y enc s ts)
    (fun i => if i = 0 then o else ts[i - 1]?) ts.length ?_ ?_
  · rw [h0] at key
    exact ⟨_, key⟩
  · intro i hi
    have hd : ts.drop i = ts[i] :: ts.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hg : (rLoadF eRi Y enc s ts i).get .T1 = ts.drop i := by
      simp [rLoadF, Stk.get_set_ne _ hY.symm]
    rw [hp, stepAux_popA, hg, hd]
    simp only [List.head?_cons, List.tail_cons, TM2.stepAux, isNone, setReg,
      Option.isNone_some, Bool.cond_false]
    rw [stepAux_pushRs, stepAux_pushA, stepAux_go, hgs]
    simp only [ocfg, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      List.getElem?_eq_getElem hi]
    congr 2
    have ht : (ts.take (i + 1)).reverse = ts[i] :: (ts.take i).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp
    apply Stk.ext'
    · simp [rLoadF, ht, Function.update_idem]
    · simp [rLoadF]
    · intro a
      simp only [rLoadF, Stk.get_setR, Stk.get_set, regB, Option.getD_some, ht]
      split_ifs <;> simp_all
  · intro i hi
    refine Stk.bnd_setR (Stk.bnd_set (Stk.bnd_set hs _ ?_) _ ?_) _ ?_
    · have := hs.2.2 .T1; simp only [Stk.get] at this; simp; omega
    · simp; omega
    · have hfl : ∀ l : List Bool, (l.flatMap fun c => (enc c).map eRi.symm).length =
          gs.length * l.length := by
        intro l; induction l with
        | nil => simp
        | cons c l ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
            hlen, ih, List.length_cons]; ring
      rw [List.length_append, hfl, List.length_reverse]
      have := Nat.mul_le_mul_left gs.length (List.length_take_le' i ts)
      omega


private theorem wStk_ne (w : W) : wStk w ≠ .T1 := by cases w <;> decide

private theorem Stk.t_eq (s : Stk R P) : s.t = s.get .T1 := rfl

private theorem Stk.r_eq (s : Stk R P) : s.r = s.get .Rnd := rfl

private theorem Stk.c_eq (s : Stk R P) : s.c = s.get .Cnt := rfl

private theorem Stk.x_eq (s : Stk R P) : s.x = s.get .X := rfl

private theorem stepAux_popP (k : P.K) (g : Oσ R P → Option (P.Γ k) → Oσ R P)
    (q : TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)) (v : Oσ R P) (s : Stk R P) :
    TM2.stepAux (.pop (.inr (.inl k)) g q) v s.f =
      TM2.stepAux q (g v (s.sp k).head?) (s.setP k (s.sp k).tail).f := by
  simp only [TM2.stepAux]
  rw [show s.f (.inr (.inl k)) = s.sp k from rfl, Stk.upd_P]
  rfl

private theorem stepAux_popR (k : R.K) (g : Oσ R P → Option (R.Γ k) → Oσ R P)
    (q : TM2.Stmt (OΓ R P) (OΛ R P) (Oσ R P)) (v : Oσ R P) (s : Stk R P) :
    TM2.stepAux (.pop (.inl k) g q) v s.f =
      TM2.stepAux q (g v (s.sr k).head?) (s.setR k (s.sr k).tail).f := by
  simp only [TM2.stepAux]
  rw [show s.f (.inl k) = s.sr k from rfl, Stk.upd_R]
  rfl

private theorem incA_loop (b : ℕ) (w : W) : ∀ (l : List Bool) (s : Stk R P) (vr : R.σ)
    (vp : P.σ) (o : Option Bool) (an : Bool), s.get (wStk w) = l → s.Bnd b →
    l.length + s.t.length ≤ b →
    ∃ o', Relation.ReflTransGen (OStep eRi eRo ePi b) (ocfg (.incA w) vr vp o an s)
      (ocfg (if false ∈ l then .incB w else .incBo w) vr vp o' an
        ((s.set (wStk w) (incRes l).1).set .T1 (List.replicate (incRes l).2 false ++ s.t))) := by
  have hne := wStk_ne w
  intro l
  induction l with
  | nil =>
    intro s vr vp o an hA hs _
    have ht : (s.set (wStk w) (incRes []).1).set .T1
        (List.replicate (incRes []).2 false ++ s.t) = s := by
      simp only [incRes, List.replicate_zero, List.nil_append]
      rw [← hA, Stk.set_get, Stk.t_eq, Stk.set_get]
    rw [ht]
    refine ⟨none, Relation.ReflTransGen.single (ostep eRi eRo ePi b ?_ (Stk.bnd_f hs))⟩
    rw [pop_empty eRi eRo ePi rfl _ s hA]
    rfl
  | cons x l ih =>
    intro s vr vp o an hA hs hb
    cases x with
    | false =>
      have ht : (s.set (wStk w) (incRes (false :: l)).1).set .T1
          (List.replicate (incRes (false :: l)).2 false ++ s.t) = s.set (wStk w) (true :: l) := by
        simp only [incRes, List.replicate_zero, List.nil_append]
        rw [Stk.t_eq, ← Stk.get_set_ne s hne.symm (true :: l), Stk.set_get]
      have hs₁ : (s.set (wStk w) (true :: l)).Bnd b :=
        Stk.bnd_set hs _ (by simp at hb ⊢; omega)
      rw [ht]
      refine ⟨some false, Relation.ReflTransGen.single (ostep eRi eRo ePi b ?_ (Stk.bnd_f hs₁))⟩
      change TM2.stepAux (popA R P (wStk w) _) _ _ = _
      rw [stepAux_popA, hA]
      simp only [List.head?_cons, List.tail_cons, TM2.stepAux, isNone, setReg,
        Option.isNone_some, Bool.cond_false, regB, Option.getD_some]
      rw [stepAux_pushA, stepAux_go, Stk.get_set_self, Stk.set_set_self]
      rfl
    | true =>
      have hs₁ : ((s.set (wStk w) l).set .T1 (false :: s.t)).Bnd b :=
        Stk.bnd_set (Stk.bnd_set hs _ (by simp at hb ⊢; omega)) _ (by simp at hb ⊢; omega)
      obtain ⟨o', h⟩ := ih ((s.set (wStk w) l).set .T1 (false :: s.t)) vr vp (some true) an
        (by rw [Stk.get_set_ne _ hne, Stk.get_set_self]) hs₁
        (by simp only [List.length_cons] at hb; rw [Stk.t_eq, Stk.get_set_self]; simp; omega)
      refine ⟨o', Relation.ReflTransGen.head (ostep eRi eRo ePi b
        (c := ocfg (.incA w) vr vp (some true) an ((s.set (wStk w) l).set .T1 (false :: s.t)))
        ?_ (Stk.bnd_f hs₁)) ?_⟩
      · change TM2.stepAux (popA R P (wStk w) _) _ _ = _
        rw [stepAux_popA, hA]
        simp only [List.head?_cons, List.tail_cons, TM2.stepAux, isNone, setReg,
          Option.isNone_some, Bool.cond_false, regB, Option.getD_some, Bool.cond_true]
        rw [stepAux_pushA, stepAux_go, Stk.get_set_ne _ hne.symm]
        rfl
      · convert h using 2
        · simp
        · apply Stk.ext'
          · simp
          · simp
          · intro a
            simp only [Stk.get_set, incRes, List.replicate_succ', Stk.t_eq]
            split_ifs <;> simp_all

private theorem pout_loop (b : ℕ) : ∀ (j : ℕ) (s : Stk R P) (vr : R.σ) (vp : P.σ)
    (o : Option Bool) (an : Bool), (s.sp P.k₁).length = 3 * j → s.Bnd b →
    j + s.r.length ≤ b → j + s.c.length ≤ b →
    ∃ o', Relation.ReflTransGen (OStep eRi eRo ePi b) (ocfg .pOut vr vp o an s)
      (ocfg .pOut vr vp o' an (((s.setP P.k₁ []).set .Rnd (List.replicate j false ++ s.r)).set
        .Cnt (List.replicate j true ++ s.c))) := by
  intro j
  induction j with
  | zero =>
    intro s vr vp o an hl _ _ _
    refine ⟨o, ?_⟩
    have hsp : s.sp P.k₁ = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    convert Relation.ReflTransGen.refl using 2
    apply Stk.ext'
    · simp
    · funext k; by_cases hk : k = P.k₁
      · subst hk; simp [hsp]
      · simp [Function.update_of_ne hk]
    · intro a; simp only [Stk.get_set, Stk.get_setP]; split_ifs <;> simp_all [Stk.get]
  | succ j ih =>
    intro s vr vp o an hl hs h1 h2
    obtain ⟨a₁, a₂, a₃, rest, hsp⟩ : ∃ a₁ a₂ a₃ rest, s.sp P.k₁ = a₁ :: a₂ :: a₃ :: rest := by
      match h : s.sp P.k₁ with
      | a₁ :: a₂ :: a₃ :: rest => exact ⟨a₁, a₂, a₃, rest, rfl⟩
      | [] => rw [h] at hl; simp at hl
      | [_] => rw [h] at hl; simp at hl; omega
      | [_, _] => rw [h] at hl; simp at hl; omega
    have hrest : rest.length = 3 * j := by rw [hsp] at hl; simp at hl; omega
    set s₁ := ((s.setP P.k₁ rest).set .Rnd (false :: s.r)).set .Cnt (true :: s.c) with hs₁def
    have hs₁ : s₁.Bnd b := by
      refine Stk.bnd_set (Stk.bnd_set (Stk.bnd_setP hs _ ?_) _ ?_) _ ?_
      · have := hs.2.1 P.k₁; rw [hsp] at this; simp at this; omega
      · simp; omega
      · simp; omega
    obtain ⟨o', h⟩ := ih s₁ vr vp (some true) an (by simp [s₁, hrest]) hs₁
      (by rw [show s₁.r = false :: s.r from rfl]; simp; omega)
      (by rw [show s₁.c = true :: s.c from rfl]; simp; omega)
    refine ⟨o', Relation.ReflTransGen.head (ostep eRi eRo ePi b
      (c := ocfg .pOut vr vp (some true) an s₁) ?_ (Stk.bnd_f hs₁)) ?_⟩
    · simp only [prog]
      rw [stepAux_popP, hsp]
      simp only [List.head?_cons, List.tail_cons, Option.map_some, isNone, setReg,
        Option.isNone_some, Bool.cond_false, TM2.stepAux.eq_5]
      rw [stepAux_popP]
      simp only [Stk.sp_setP, Function.update_self, List.tail_cons]
      rw [stepAux_popP]
      simp only [Stk.sp_setP, Function.update_self, List.tail_cons]
      rw [stepAux_pushA, stepAux_pushA, stepAux_go]
      simp only [ocfg, s₁]
      congr 2
      apply Stk.ext'
      · simp
      · simp [Function.update_idem]
      · clear ih h
        intro a; simp only [Stk.get_set, Stk.get_setP]; split_ifs <;> simp_all [Stk.get]
    · convert h using 2
      apply Stk.ext'
      · simp [s₁]
      · simp [s₁, Function.update_idem]
      · clear ih h
        intro a
        simp only [s₁, Stk.r_eq, Stk.c_eq, Stk.get_set, Stk.get_setP, List.replicate_succ',
          List.append_assoc, List.singleton_append]
        split_ifs <;> simp_all

private theorem fin_loop (b : ℕ) : ∀ (c : List Bool) (s : Stk R P) (vr : R.σ) (vp : P.σ)
    (o : Option Bool) (an : Bool), s.get .Cnt = c → s.Bnd b →
    ∃ o', Relation.ReflTransGen (OStep eRi eRo ePi b) (ocfg .fin vr vp o an s)
      (ocfg .fin vr vp o' (c.getLastD an) (s.set .Cnt [])) := by
  intro c
  induction c with
  | nil =>
    intro s vr vp o an hc _
    refine ⟨o, ?_⟩
    rw [List.getLastD_nil, ← hc, Stk.set_get]
  | cons x c ih =>
    intro s vr vp o an hc hs
    have hs₁ : (s.set .Cnt c).Bnd b := Stk.bnd_set hs _ (by
      have := hs.2.2 .Cnt; rw [hc] at this; simp at this; omega)
    obtain ⟨o', h⟩ := ih (s.set .Cnt c) vr vp (some x) x (Stk.get_set_self _ _ _) hs₁
    refine ⟨o', Relation.ReflTransGen.head (ostep eRi eRo ePi b
      (c := ocfg .fin vr vp (some x) x (s.set .Cnt c)) ?_ (Stk.bnd_f hs₁)) ?_⟩
    · change TM2.stepAux (popA R P .Cnt _) _ _ = _
      rw [stepAux_popA, hc]
      simp only [List.head?_cons, List.tail_cons, TM2.stepAux, isNone, setReg,
        Option.isNone_some, Bool.cond_false, regB, Option.getD_some]
      rfl
    · rw [List.getLastD_cons]
      simpa using h

/-! #### Running the embedded machines -/

private def labR : Option R.Λ → OΛ R P
  | some l => .inl l
  | none => lb R P .m5

private def labP : Option P.Λ → OΛ R P
  | some l => .inr (.inl l)
  | none => lb R P .pOut

private theorem stepAux_liftR (rest : P.σ × Option Bool × Bool) (s : Stk R P) :
    ∀ (q : TM2.Stmt R.Γ R.Λ R.σ) (v : R.σ) (S : ∀ k, List (R.Γ k)),
      TM2.stepAux (liftR R P q) (v, rest) ({ s with sr := S } : Stk R P).f =
        ⟨some (labR (TM2.stepAux q v S).l), ((TM2.stepAux q v S).var, rest),
          ({ s with sr := (TM2.stepAux q v S).stk } : Stk R P).f⟩ := by
  intro q
  induction q with
  | push k f q ih =>
    intro v S
    simp only [liftR, TM2.stepAux]
    rw [show ({ s with sr := S } : Stk R P).f (.inl k) = S k from rfl, Stk.upd_R]
    exact ih _ _
  | peek k f q ih => intro v S; exact ih _ _
  | pop k f q ih =>
    intro v S
    simp only [liftR, TM2.stepAux]
    rw [show ({ s with sr := S } : Stk R P).f (.inl k) = S k from rfl, Stk.upd_R]
    exact ih _ _
  | load a q ih => intro v S; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [liftR, TM2.stepAux]
    cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

private theorem stepAux_liftP (vr : R.σ) (rest : Option Bool × Bool) (s : Stk R P) :
    ∀ (q : TM2.Stmt P.Γ P.Λ P.σ) (v : P.σ) (S : ∀ k, List (P.Γ k)),
      TM2.stepAux (liftP R P q) (vr, v, rest) ({ s with sp := S } : Stk R P).f =
        ⟨some (labP (TM2.stepAux q v S).l), (vr, (TM2.stepAux q v S).var, rest),
          ({ s with sp := (TM2.stepAux q v S).stk } : Stk R P).f⟩ := by
  intro q
  induction q with
  | push k f q ih =>
    intro v S
    simp only [liftP, TM2.stepAux]
    rw [show ({ s with sp := S } : Stk R P).f (.inr (.inl k)) = S k from rfl, Stk.upd_P]
    exact ih _ _
  | peek k f q ih => intro v S; exact ih _ _
  | pop k f q ih =>
    intro v S
    simp only [liftP, TM2.stepAux]
    rw [show ({ s with sp := S } : Stk R P).f (.inr (.inl k)) = S k from rfl, Stk.upd_P]
    exact ih _ _
  | load a q ih => intro v S; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [liftP, TM2.stepAux]
    cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

private def liftRc (s : Stk R P) (rest : P.σ × Option Bool × Bool) (c : R.Cfg) :
    TM2.Cfg (OΓ R P) (OΛ R P) (Oσ R P) :=
  ⟨some (labR c.l), (c.var, rest), ({ s with sr := c.stk } : Stk R P).f⟩

private def liftPc (s : Stk R P) (vr : R.σ) (rest : Option Bool × Bool) (c : P.Cfg) :
    TM2.Cfg (OΓ R P) (OΛ R P) (Oσ R P) :=
  ⟨some (labP c.l), (vr, c.var, rest), ({ s with sp := c.stk } : Stk R P).f⟩

/-- A run of `R` of at most `T` steps, embedded with the other stacks fixed. -/
private theorem run_R (b T : ℕ) (s : Stk R P) (rest : P.σ × Option Bool × Bool) (c : R.Cfg)
    (hs : s.Bnd b) (hc : ∀ k, (c.stk k).length + TM2Composition.pushBound R * T ≤ b) :
    ∀ (n : ℕ) (d : R.Cfg), (flip bind R.step)^[n] (some c) = some d → n ≤ T →
      Relation.ReflTransGen (OStep eRi eRo ePi b) (liftRc s rest c) (liftRc s rest d) := by
  intro n
  induction n with
  | zero =>
    intro d h _
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro d h hn
    rw [Function.iterate_succ_apply'] at h
    change Option.bind ((flip bind R.step)^[n] (some c)) R.step = some d at h
    obtain ⟨e, he, hed⟩ := Option.bind_eq_some_iff.mp h
    refine (ih e he (by omega)).tail ⟨?_, ?_⟩
    · obtain ⟨l | l, v, S⟩ := e
      · simp [FinTM2.step, TM2.step] at hed
      · simp only [FinTM2.step, TM2.step] at hed
        obtain rfl := Option.some.inj hed
        change some (TM2.stepAux (liftR R P (R.m l)) (v, rest)
          ({ s with sr := S } : Stk R P).f) = _
        rw [stepAux_liftR]
        rfl
    · have hlen := TM2Composition.length_iter R
      rintro (k | k | a)
      · have h1 := hlen k (n + 1) c d (by rw [Function.iterate_succ_apply']; exact h)
        have h2 := hc k
        have h3 : TM2Composition.pushBound R * (n + 1) ≤ TM2Composition.pushBound R * T :=
          Nat.mul_le_mul_left _ hn
        exact h1.trans (by omega)
      · exact hs.2.1 k
      · have := hs.2.2 a; cases a <;> exact this

/-- A run of `P` of at most `T` steps, embedded with the other stacks fixed. -/
private theorem run_P (b T : ℕ) (s : Stk R P) (vr : R.σ) (rest : Option Bool × Bool)
    (c : P.Cfg) (hs : s.Bnd b)
    (hc : ∀ k, (c.stk k).length + TM2Composition.pushBound P * T ≤ b) :
    ∀ (n : ℕ) (d : P.Cfg), (flip bind P.step)^[n] (some c) = some d → n ≤ T →
      Relation.ReflTransGen (OStep eRi eRo ePi b) (liftPc s vr rest c) (liftPc s vr rest d) := by
  intro n
  induction n with
  | zero =>
    intro d h _
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro d h hn
    rw [Function.iterate_succ_apply'] at h
    change Option.bind ((flip bind P.step)^[n] (some c)) P.step = some d at h
    obtain ⟨e, he, hed⟩ := Option.bind_eq_some_iff.mp h
    refine (ih e he (by omega)).tail ⟨?_, ?_⟩
    · obtain ⟨l | l, v, S⟩ := e
      · simp [FinTM2.step, TM2.step] at hed
      · simp only [FinTM2.step, TM2.step] at hed
        obtain rfl := Option.some.inj hed
        change some (TM2.stepAux (liftP R P (P.m l)) (vr, v, rest)
          ({ s with sp := S } : Stk R P).f) = _
        rw [stepAux_liftP]
        rfl
    · have hlen := TM2Composition.length_iter P
      rintro (k | k | a)
      · exact hs.1 k
      · have h1 := hlen k (n + 1) c d (by rw [Function.iterate_succ_apply']; exact h)
        have h2 := hc k
        have h3 : TM2Composition.pushBound P * (n + 1) ≤ TM2Composition.pushBound P * T :=
          Nat.mul_le_mul_left _ hn
        exact h1.trans (by omega)
      · have := hs.2.2 a; cases a <;> exact this

/-! #### Preparing the counters -/

private def s0 (x : List Bool) : Stk R P := ⟨fun _ => [], fun _ => [], x, [], [], []⟩

private def sM (x r c : List Bool) : Stk R P := ⟨fun _ => [], fun _ => [], x, r, c, []⟩

private theorem Stk.bnd_mk {b : ℕ} {sr : ∀ k, List (R.Γ k)} {sp : ∀ k, List (P.Γ k)}
    {x r c t : List Bool} (h1 : ∀ k, (sr k).length ≤ b) (h2 : ∀ k, (sp k).length ≤ b)
    (hx : x.length ≤ b) (hr : r.length ≤ b) (hc : c.length ≤ b) (ht : t.length ≤ b) :
    (⟨sr, sp, x, r, c, t⟩ : Stk R P).Bnd b :=
  ⟨h1, h2, fun a => by cases a <;> assumption⟩

private theorem haltList_stk (M : FinTM2) (l : List (M.Γ M.k₁)) :
    (haltList M l).stk = Function.update (fun _ => []) M.k₁ l := by
  funext k
  by_cases h : k = M.k₁
  · subst h; simp [haltList]
  · simp [haltList, h]

private theorem prep (b TP m : ℕ) (x : List Bool) (outP : List (P.Γ P.k₁))
    (hout : outP.length = 3 * m) (n : ℕ) (hn : n ≤ TP)
    (hrun : (flip bind P.step)^[n] (some (initList P (x.flatMap (encP ePi)))) =
      some (haltList P outP))
    (hb1 : 3 * x.length + TM2Composition.pushBound P * TP ≤ b) (hb2 : m + 2 ≤ b) :
    ∃ o, Relation.ReflTransGen (OStep eRi eRo ePi b)
      (ocfg .pMove R.initialState P.initialState none false (s0 x))
      (ocfg .m1 R.initialState P.initialState o false
        (sM x (List.replicate m false) (List.replicate m true ++ [false, false]))) := by
  have hxb : x.length ≤ b := by omega
  have hb0 : (s0 x : Stk R P).Bnd b := Stk.bnd_mk (fun _ => Nat.zero_le _)
    (fun _ => Nat.zero_le _) hxb (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  -- move the input onto the scratch stack
  obtain ⟨o₁, h₁⟩ := move_loop eRi eRo ePi b (self := .pMove) (A := .X) (B := .T1) (by decide)
    id (fun _ _ _ _ => rfl) rfl x (s0 x) R.initialState P.initialState none false rfl hb0
    (by simpa [s0, Stk.get] using hxb)
  set s1 : Stk R P := ⟨fun _ => [], fun _ => [], [], [], [], x.reverse⟩ with hs1
  have e1 : (((s0 x : Stk R P).set .X []).set .T1
      ((x.map id).reverse ++ (s0 x : Stk R P).get .T1)) = s1 := by
    simp [s0, s1, Stk.set, Stk.get]
  rw [e1] at h₁
  set s2 : Stk R P := ⟨fun _ => [], fun _ => [], [], [], [false, false], x.reverse⟩ with hs2
  have hb2' : s2.Bnd b := Stk.bnd_mk (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (by simp; omega) (by simp; omega)
  have h₂ : OStep eRi eRo ePi b (ocfg .pMove R.initialState P.initialState o₁ false s1)
      (ocfg .pLoad R.initialState P.initialState none false s2) := by
    refine ostep eRi eRo ePi b ?_ (Stk.bnd_f hb2')
    rw [pop_empty eRi eRo ePi rfl _ s1 rfl, stepAux_pushA, stepAux_pushA, stepAux_go]
    rfl
  -- load the input of the size machine
  obtain ⟨o₃, h₃⟩ := pload_loop eRi eRo ePi b x.reverse s2 R.initialState P.initialState none
    false rfl hb2' (by simp [s2]; omega) (by simp [s2]; omega)
  set s3 : Stk R P := ⟨fun _ => [], Function.update (fun _ => []) P.k₀ (x.flatMap (encP ePi)),
    x, [], [false, false], []⟩ with hs3
  have e3 : pLoadF ePi s2 x.reverse x.reverse.length = s3 := by
    have ht : x.reverse.take x.length = x.reverse := List.take_of_length_le (by simp)
    simp [pLoadF, s2, s3, Stk.set, Stk.setP, ht]
  rw [e3] at h₃
  have hb3 : s3.Bnd b := by
    refine Stk.bnd_mk (fun _ => Nat.zero_le _) (fun k => ?_) hxb (Nat.zero_le _)
      (by simp; omega) (Nat.zero_le _)
    by_cases hk : k = P.k₀
    · subst hk
      have : (x.flatMap (encP ePi)).length = 3 * x.length := by
        induction x with
        | nil => rfl
        | cons c x ih => simp [encP]; omega
      simp only [Function.update_self, this]
      omega
    · simp [Function.update_of_ne hk]
  have h₄ : OStep eRi eRo ePi b (ocfg .pLoad R.initialState P.initialState o₃ false s3)
      (liftPc s3 R.initialState (none, false) (initList P (x.flatMap (encP ePi)))) := by
    refine ostep eRi eRo ePi b ?_ ?_
    · rw [pop_empty eRi eRo ePi rfl _ s3 rfl]
      simp only [TM2.stepAux, liftPc, labP]
      congr
      simp only [s3, ← TM2Composition.update_nil_eq_initList]
    · simp only [liftPc, ← TM2Composition.update_nil_eq_initList]
      exact Stk.bnd_f hb3
  -- run the size machine
  have h₅ := run_P eRi eRo ePi b TP s3 R.initialState (none, false) _ hb3 (fun k =>
    (Nat.add_le_add_right (TM2Composition.initList_stk_length_le P _ k) _).trans
      (by
        have : (x.flatMap (encP ePi)).length = 3 * x.length := by
          induction x with
          | nil => rfl
          | cons c x ih => simp [encP]; omega
        omega)) n _ hrun hn
  set s4 : Stk R P := ⟨fun _ => [], Function.update (fun _ => []) P.k₁ outP,
    x, [], [false, false], []⟩ with hs4
  have e4 : liftPc s3 R.initialState (none, false) (haltList P outP) =
      ocfg .pOut R.initialState P.initialState none false s4 := by
    simp only [liftPc, labP, ocfg, haltList_stk]
    rfl
  rw [e4] at h₅
  have hb4 : s4.Bnd b := by
    refine Stk.bnd_mk (fun _ => Nat.zero_le _) (fun k => ?_) hxb (Nat.zero_le _)
      (by simp; omega) (Nat.zero_le _)
    have hl := TM2Composition.length_iter P k n _ _ hrun
    rw [haltList_stk] at hl
    have hi := TM2Composition.initList_stk_length_le P (x.flatMap (encP ePi)) k
    have h3 : (x.flatMap (encP ePi)).length = 3 * x.length := by
      induction x with
      | nil => rfl
      | cons c x ih => simp [encP]; omega
    have := Nat.mul_le_mul_left (TM2Composition.pushBound P) hn
    omega
  -- decode the counters
  obtain ⟨o₆, h₆⟩ := pout_loop eRi eRo ePi b m s4 R.initialState P.initialState none false
    (by simp [s4, hout]) hb4 (by simp [s4]; omega) (by simp [s4]; omega)
  set s5 : Stk R P := sM x (List.replicate m false) (List.replicate m true ++ [false, false])
    with hs5
  have e6 : ((s4.setP P.k₁ []).set .Rnd (List.replicate m false ++ s4.r)).set .Cnt
      (List.replicate m true ++ s4.c) = s5 := by
    simp only [s4, s5, sM, Stk.setP, Stk.set, Function.update_idem, List.append_nil]
    congr 1
    funext k
    by_cases hk : k = P.k₁
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  rw [e6] at h₆
  have hb5 : s5.Bnd b := Stk.bnd_mk (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) hxb
    (by simp; omega) (by simp; omega) (Nat.zero_le _)
  have h₇ : OStep eRi eRo ePi b (ocfg .pOut R.initialState P.initialState o₆ false s5)
      (ocfg .m1 R.initialState P.initialState none false s5) := by
    refine ostep eRi eRo ePi b ?_ (Stk.bnd_f hb5)
    simp only [prog]
    rw [stepAux_popP]
    simp only [s5, sM, List.head?_nil, Option.map_none, TM2.stepAux, isNone, setReg,
      Option.isNone_none, Bool.cond_true, List.tail_nil]
    rw [stepAux_go]
    simp only [ocfg, Stk.setP]
    congr 3
    funext k
    by_cases hk : k = P.k₁
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  exact ⟨none, ((((h₁.tail h₂).trans h₃).tail h₄).trans h₅ |>.trans h₆).tail h₇⟩

/-! #### One round of the enumeration -/

private theorem inc_run (b : ℕ) (w : W) (s : Stk R P) (vr : R.σ) (vp : P.σ) (o : Option Bool)
    (an : Bool) (hT : s.t = []) (hs : s.Bnd b) (hl : (s.get (wStk w)).length ≤ b) :
    ∃ o', Relation.ReflTransGen (OStep eRi eRo ePi b) (ocfg (.incA w) vr vp o an s)
      (ocfg (if false ∈ s.get (wStk w) then wNext w else wNextO w) vr vp o' an
        (s.set (wStk w) (incL (s.get (wStk w))))) := by
  have hne := wStk_ne w
  set l := s.get (wStk w) with hldef
  obtain ⟨o₁, h₁⟩ := incA_loop eRi eRo ePi b w l s vr vp o an rfl hs (by rw [hT]; simpa using hl)
  set s' := (s.set (wStk w) (incRes l).1).set .T1 (List.replicate (incRes l).2 false ++ s.t)
  have hres := incRes_length l
  have hs' : s'.Bnd b := Stk.bnd_set (Stk.bnd_set hs _ (by omega)) _ (by rw [hT]; simp; omega)
  have hfin : (s'.set .T1 []).set (wStk w) (((List.replicate (incRes l).2 false).map
      fun _ => false).reverse ++ s'.get (wStk w)) = s.set (wStk w) (incL l) := by
    apply Stk.ext'
    · simp [s']
    · simp [s']
    · intro a
      simp only [s', Stk.get_set, ← incRes_spec l, List.map_replicate, List.reverse_replicate]
      split_ifs <;> simp_all [Stk.t_eq]
  have hbl : ((incRes l).2 + (s'.get (wStk w)).length ≤ b) := by
    simp only [s', Stk.get_set_ne _ hne, Stk.get_set_self]; omega
  have hsfin : (s.set (wStk w) (incL l)).Bnd b := Stk.bnd_set hs _ (by rw [length_incL]; exact hl)
  have hT' : (s.set (wStk w) (incL l)).get .T1 = [] := by
    rw [Stk.get_set_ne _ hne.symm]; exact hT
  by_cases hf : false ∈ l
  · simp only [hf, ↓reduceIte] at h₁
    obtain ⟨o₂, h₂⟩ := move_loop eRi eRo ePi b (self := .incB w) (A := .T1) (B := wStk w)
      hne.symm (fun _ => false) (fun _ _ _ _ => rfl) rfl (List.replicate (incRes l).2 false) s'
      vr vp o₁ an (by simp [s', hT]) hs' (by simpa using hbl)
    rw [hfin] at h₂
    refine ⟨none, (h₁.trans h₂).tail (ostep eRi eRo ePi b ?_ (Stk.bnd_f hsfin))⟩
    rw [pop_empty eRi eRo ePi rfl _ _ hT', stepAux_go]
    simp only [hf, ↓reduceIte]
    rfl
  · simp only [hf, ↓reduceIte] at h₁
    obtain ⟨o₂, h₂⟩ := move_loop eRi eRo ePi b (self := .incBo w) (A := .T1) (B := wStk w)
      hne.symm (fun _ => false) (fun _ _ _ _ => rfl) rfl (List.replicate (incRes l).2 false) s'
      vr vp o₁ an (by simp [s', hT]) hs' (by simpa using hbl)
    rw [hfin] at h₂
    refine ⟨none, (h₁.trans h₂).tail (ostep eRi eRo ePi b ?_ (Stk.bnd_f hsfin))⟩
    rw [pop_empty eRi eRo ePi rfl _ _ hT', stepAux_go]
    simp only [hf, ↓reduceIte]
    rfl

/-- The input of `R` on the pair `(x, r)`, in the canonical encoding. -/
private def encXR (x r : List Bool) : List Bool :=
  x.flatMap (fun c => [true, true, true, c, true, false]) ++
    false :: r.flatMap (fun c => [true, c, false])

private theorem length_flatMap_const {l : List Bool} {k : ℕ} {f : Bool → List Bool}
    (h : ∀ c, (f c).length = k) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons c l ih => simp only [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; ring

private theorem length_encXR (x r : List Bool) :
    (encXR x r).length = 6 * x.length + 1 + 3 * r.length := by
  simp only [encXR, List.length_append, List.length_cons]
  rw [length_flatMap_const (f := fun c => [true, true, true, c, true, false]) (k := 6)
    (fun _ => rfl), length_flatMap_const (f := fun c => [true, c, false]) (k := 3) (fun _ => rfl)]
  ring

private theorem round (b TR : ℕ) (x r c : List Bool) (β : Bool) (n : ℕ) (hn : n ≤ TR)
    (hrun : (flip bind R.step)^[n] (some (initList R ((encXR x r).map eRi.symm))) =
      some (haltList R [eRo.symm β]))
    (hb1 : (encXR x r).length + TM2Composition.pushBound R * TR ≤ b)
    (hb2 : x.length + r.length + c.length ≤ b) (o : Option Bool) :
    ∃ o', Relation.ReflTransGen (OStep eRi eRo ePi b)
      (ocfg .m1 R.initialState P.initialState o false (sM x r c))
      (ocfg (if false ∈ r then .m1 else .fin) R.initialState P.initialState o' false
        (sM x (incL r) (if β then incL (incL c) else c))) := by
  have hlen := length_encXR x r
  have hnil : ∀ k, (([] : List (R.Γ k))).length ≤ b := fun _ => Nat.zero_le _
  have hnilP : ∀ k, (([] : List (P.Γ k))).length ≤ b := fun _ => Nat.zero_le _
  have hsM : ∀ r' c' : List Bool, r'.length ≤ b → c'.length ≤ b →
      (sM x r' c' : Stk R P).Bnd b := fun r' c' h1 h2 =>
    Stk.bnd_mk hnil hnilP (by omega) h1 h2 (Nat.zero_le _)
  -- move the random string onto the scratch stack
  obtain ⟨o₁, h₁⟩ := move_loop eRi eRo ePi b (self := .m1) (A := .Rnd) (B := .T1) (by decide)
    id (fun _ _ _ _ => rfl) rfl r (sM x r c) R.initialState P.initialState o false rfl
    (hsM r c (by omega) (by omega)) (by simp [sM, Stk.get]; omega)
  set t1 : Stk R P := ⟨fun _ => [], fun _ => [], x, [], c, r.reverse⟩
  have e1 : (((sM x r c : Stk R P).set .Rnd []).set .T1
      ((r.map id).reverse ++ (sM x r c : Stk R P).get .T1)) = t1 := by
    simp [sM, t1, Stk.set, Stk.get]
  rw [e1] at h₁
  have ht1 : t1.Bnd b := Stk.bnd_mk hnil hnilP (by omega) (Nat.zero_le _) (by omega)
    (by simp; omega)
  have h₁x : OStep eRi eRo ePi b (ocfg .m1 R.initialState P.initialState o₁ false t1)
      (ocfg .m2 R.initialState P.initialState none false t1) :=
    ostep eRi eRo ePi b (by rw [pop_empty eRi eRo ePi rfl _ t1 rfl, stepAux_go]; rfl)
      (Stk.bnd_f ht1)
  -- push the encoding of the random string on the input of `R`
  obtain ⟨o₂, h₂⟩ := rload_loop eRi eRo ePi b (self := .m2) (Y := .Rnd) (by decide)
    (gs := [fun _ => false, regB R P, fun _ => true]) (fun c => [true, c, false]) rfl
    (fun c _ _ _ => by simp [regB]) (fun _ => rfl) r.reverse t1 R.initialState P.initialState
    none false rfl ht1 (by simp [t1, Stk.get]; omega) (by simp [t1]; omega)
  set t2 : Stk R P := ⟨Function.update (fun _ => []) R.k₀
    (r.flatMap fun c => [eRi.symm true, eRi.symm c, eRi.symm false]), fun _ => [], x, r, c, []⟩
  have e2 : rLoadF eRi .Rnd (fun c => [true, c, false]) t1 r.reverse r.reverse.length = t2 := by
    have ht : r.reverse.take r.length = r.reverse := List.take_of_length_le (by simp)
    simp [rLoadF, t1, t2, Stk.set, Stk.setR, Stk.get, ht]
  rw [e2] at h₂
  set t2' : Stk R P := ⟨Function.update (fun _ => []) R.k₀ (eRi.symm false ::
    r.flatMap fun c => [eRi.symm true, eRi.symm c, eRi.symm false]), fun _ => [], x, r, c, []⟩
  have hR0 : ∀ l : List (R.Γ R.k₀), l.length ≤ b → ∀ k,
      (Function.update (fun k => ([] : List (R.Γ k))) R.k₀ l k).length ≤ b := by
    intro l hl k
    by_cases hk : k = R.k₀
    · subst hk; simpa using hl
    · simp [Function.update_of_ne hk]
  have hrl : (r.flatMap fun c => [eRi.symm true, eRi.symm c, eRi.symm false]).length =
      3 * r.length := by
    induction r with
    | nil => rfl
    | cons a r ih => simp; omega
  have ht2' : t2'.Bnd b := Stk.bnd_mk (hR0 _ (by simp [hrl]; omega)) hnilP (by omega)
    (by omega) (by omega) (Nat.zero_le _)
  have h₂x : OStep eRi eRo ePi b (ocfg .m2 R.initialState P.initialState o₂ false t2)
      (ocfg .m3 R.initialState P.initialState none false t2') := by
    refine ostep eRi eRo ePi b ?_ (Stk.bnd_f ht2')
    rw [pop_empty eRi eRo ePi rfl _ t2 rfl, stepAux_pushRs, stepAux_go]
    simp only [ocfg, t2, t2', Stk.setR, List.map_cons, List.map_nil, List.reverse_singleton,
      List.singleton_append, Function.update_idem, Function.update_self, setReg]
  -- move the input onto the scratch stack
  obtain ⟨o₃, h₃⟩ := move_loop eRi eRo ePi b (self := .m3) (A := .X) (B := .T1) (by decide)
    id (fun _ _ _ _ => rfl) rfl x t2' R.initialState P.initialState none false rfl ht2'
    (by simp [t2', Stk.get]; omega)
  set t3 : Stk R P := ⟨Function.update (fun _ => []) R.k₀ (eRi.symm false ::
    r.flatMap fun c => [eRi.symm true, eRi.symm c, eRi.symm false]), fun _ => [], [], r, c,
      x.reverse⟩
  have e3 : ((t2'.set .X []).set .T1 ((x.map id).reverse ++ t2'.get .T1)) = t3 := by
    simp [t2', t3, Stk.set, Stk.get]
  rw [e3] at h₃
  have ht3 : t3.Bnd b := Stk.bnd_mk (hR0 _ (by simp [hrl]; omega)) hnilP (Nat.zero_le _)
    (by omega) (by omega) (by simp; omega)
  have h₃x : OStep eRi eRo ePi b (ocfg .m3 R.initialState P.initialState o₃ false t3)
      (ocfg .m4 R.initialState P.initialState none false t3) :=
    ostep eRi eRo ePi b (by rw [pop_empty eRi eRo ePi rfl _ t3 rfl, stepAux_go]; rfl)
      (Stk.bnd_f ht3)
  -- push the encoding of the input on the input of `R`
  obtain ⟨o₄, h₄⟩ := rload_loop eRi eRo ePi b (self := .m4) (Y := .X) (by decide)
    (gs := [fun _ => false, fun _ => true, regB R P, fun _ => true, fun _ => true,
      fun _ => true]) (fun c => [true, true, true, c, true, false]) rfl
    (fun c _ _ _ => by simp [regB]) (fun _ => rfl) x.reverse t3 R.initialState P.initialState
    none false rfl ht3 (by simp [t3, Stk.get]; omega) (by simp [t3, hrl]; omega)
  set t4 : Stk R P := ⟨Function.update (fun _ => []) R.k₀ ((encXR x r).map eRi.symm),
    fun _ => [], x, r, c, []⟩
  have e4 : rLoadF eRi .X (fun c => [true, true, true, c, true, false]) t3 x.reverse
      x.reverse.length = t4 := by
    have ht : x.reverse.take x.length = x.reverse := List.take_of_length_le (by simp)
    simp [rLoadF, t3, t4, Stk.set, Stk.setR, Stk.get, ht, encXR, List.map_flatMap]
  rw [e4] at h₄
  have ht4 : t4.Bnd b := Stk.bnd_mk (hR0 _ (by simp; omega)) hnilP (by omega) (by omega)
    (by omega) (Nat.zero_le _)
  have h₄x : OStep eRi eRo ePi b (ocfg .m4 R.initialState P.initialState o₄ false t4)
      (liftRc t4 (P.initialState, none, false) (initList R ((encXR x r).map eRi.symm))) := by
    refine ostep eRi eRo ePi b ?_ ?_
    · rw [pop_empty eRi eRo ePi rfl _ t4 rfl]
      simp only [TM2.stepAux, liftRc, labR]
      congr
      simp only [t4, ← TM2Composition.update_nil_eq_initList]
    · simp only [liftRc, ← TM2Composition.update_nil_eq_initList]
      exact Stk.bnd_f ht4
  -- run `R`
  have h₅ := run_R eRi eRo ePi b TR t4 (P.initialState, none, false) _ ht4 (fun k =>
    (Nat.add_le_add_right (TM2Composition.initList_stk_length_le R _ k) _).trans
      (by simp; omega)) n _ hrun hn
  set t5 : Stk R P := ⟨Function.update (fun _ => []) R.k₁ [eRo.symm β], fun _ => [], x, r, c, []⟩
  have e5 : liftRc t4 (P.initialState, none, false) (haltList R [eRo.symm β]) =
      ocfg .m5 R.initialState P.initialState none false t5 := by
    simp only [liftRc, labR, ocfg, haltList_stk]
    rfl
  rw [e5] at h₅
  -- read the answer of `R`
  have h₆ : OStep eRi eRo ePi b (ocfg .m5 R.initialState P.initialState none false t5)
      (ocfg (if β then .incA .c1 else .incA .r) R.initialState P.initialState (some β) false
        (sM x r c)) := by
    refine ostep eRi eRo ePi b ?_ (Stk.bnd_f (hsM r c (by omega) (by omega)))
    simp only [prog]
    rw [stepAux_popR]
    simp only [t5, Function.update_self, List.head?_cons, Option.map_some,
      Equiv.apply_symm_apply, List.tail_cons, TM2.stepAux, setReg]
    have hs5 : ((⟨Function.update (fun _ => []) R.k₁ [eRo.symm β], fun _ => [], x, r, c, []⟩ :
        Stk R P).setR R.k₁ []) = sM x r c := by
      simp only [Stk.setR, sM, Function.update_idem]
      congr 1
      funext k
      by_cases hk : k = R.k₁
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    rw [hs5]
    cases β <;> rfl
  -- count the acceptance
  have hc2 : ∀ c' : List Bool, c'.length = c.length → (sM x r c' : Stk R P).Bnd b :=
    fun c' h => hsM r c' (by omega) (by omega)
  have hinc : ∃ o', Relation.ReflTransGen (OStep eRi eRo ePi b)
      (ocfg (if β then .incA .c1 else .incA .r) R.initialState P.initialState (some β) false
        (sM x r c))
      (ocfg (.incA .r) R.initialState P.initialState o' false
        (sM x r (if β then incL (incL c) else c))) := by
    cases β with
    | false => exact ⟨some false, Relation.ReflTransGen.refl⟩
    | true =>
      obtain ⟨o₇, h₇⟩ := inc_run eRi eRo ePi b .c1 (sM x r c) R.initialState P.initialState
        (some true) false rfl (hc2 c rfl) (by simp [sM, Stk.get, wStk]; omega)
      have e7 : (if false ∈ (sM x r c : Stk R P).get (wStk .c1) then wNext .c1 else wNextO .c1)
          = OL.incA .c2 := by split_ifs <;> rfl
      rw [e7] at h₇
      obtain ⟨o₈, h₈⟩ := inc_run eRi eRo ePi b .c2 ((sM x r c).set (wStk .c1)
        (incL ((sM x r c : Stk R P).get (wStk .c1)))) R.initialState P.initialState o₇ false rfl
        (hc2 (incL c) (length_incL c)) (by simp [sM, Stk.get, Stk.set, wStk, length_incL]; omega)
      have e8 : (if false ∈ ((sM x r c : Stk R P).set (wStk .c1)
          (incL ((sM x r c : Stk R P).get (wStk .c1)))).get (wStk .c2) then wNext .c2
            else wNextO .c2) = OL.incA .r := by split_ifs <;> rfl
      rw [e8] at h₈
      refine ⟨o₈, h₇.trans (h₈.trans ?_)⟩
      simp only [sM, Stk.set, Stk.get, wStk, ↓reduceIte]
      exact Relation.ReflTransGen.refl
  obtain ⟨o₇, h₇⟩ := hinc
  -- advance the random string
  obtain ⟨o₉, h₉⟩ := inc_run eRi eRo ePi b .r (sM x r (if β then incL (incL c) else c))
    R.initialState P.initialState o₇ false rfl
    (hc2 _ (by split_ifs <;> simp [length_incL])) (by simp [sM, Stk.get, wStk]; omega)
  have e9 : (if false ∈ (sM x r (if β then incL (incL c) else c) : Stk R P).get (wStk .r) then
      wNext .r else wNextO .r) = if false ∈ r then OL.m1 else OL.fin := by
    simp only [sM, Stk.get, wStk]; by_cases h : false ∈ r <;> simp [h, wNext, wNextO]
  rw [e9] at h₉
  refine ⟨o₉, ((((((((h₁.tail h₁x).trans h₂).tail h₂x).trans h₃).tail h₃x).trans h₄).tail
    h₄x |>.trans h₅).tail h₆ |>.trans h₇).trans ?_⟩
  simpa [sM, Stk.set, Stk.get, wStk] using h₉

/-! #### All rounds -/

private theorem cntBelow_le (m : ℕ) (A : List Bool → Bool) (j : ℕ) : cntBelow m A j ≤ j := by
  unfold cntBelow
  calc _ ≤ (Finset.range j).card := by
        refine Finset.card_le_card_of_injOn (fun f => valL (List.ofFn f)) (fun f hf => ?_) ?_
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          simpa using hf.1
        · intro f _ g _ h
          exact List.ofFn_injective (valL_inj (by simp) h)
    _ = j := Finset.card_range j

private theorem main_loop (b TR m : ℕ) (x : List Bool) (A : List Bool → Bool)
    (hR : ∀ r : List Bool, r.length = m → ∃ n ≤ TR,
      (flip bind R.step)^[n] (some (initList R ((encXR x r).map eRi.symm))) =
        some (haltList R [eRo.symm (A r)]))
    (hb1 : 6 * x.length + 1 + 3 * m + TM2Composition.pushBound R * TR ≤ b)
    (hb2 : x.length + m + (m + 2) ≤ b) :
    ∀ (k : ℕ) (r c : List Bool) (o : Option Bool), r.length = m → c.length = m + 2 →
      2 ^ m = valL r + k → valL c = 2 ^ m - 1 + 2 * cntBelow m A (valL r) →
      ∃ o' c', Relation.ReflTransGen (OStep eRi eRo ePi b)
        (ocfg .m1 R.initialState P.initialState o false (sM x r c))
        (ocfg .fin R.initialState P.initialState o' false (sM x (List.replicate m false) c')) ∧
        c'.length = m + 2 ∧ valL c' = 2 ^ m - 1 + 2 * cntBelow m A (2 ^ m) := by
  intro k
  induction k with
  | zero =>
    intro r c o hr _ hk _
    have := valL_lt r
    rw [hr] at this
    omega
  | succ k ih =>
    intro r c o hr hc hk hv
    obtain ⟨n, hn, hrun⟩ := hR r hr
    obtain ⟨o₁, h₁⟩ := round eRi eRo ePi b TR x r c (A r) n hn hrun
      (by rw [length_encXR, hr]; omega) (by omega) o
    have hcnt := cntBelow_le m A (valL r)
    have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hc1 : false ∈ c := by
      by_contra hf
      have h4 := valL_of_all c hf
      rw [hc, hpow] at h4
      generalize 2 ^ m = M at *
      omega
    have hc2 : false ∈ incL c := by
      by_contra hf
      have h4 := valL_of_all (incL c) hf
      rw [length_incL, hc, valL_incL c hc1, hpow] at h4
      generalize 2 ^ m = M at *
      omega
    set c'' := if A r then incL (incL c) else c with hc''
    have hlen'' : c''.length = m + 2 := by
      simp only [c'']; split_ifs <;> simp [length_incL, hc]
    have hval'' : valL c'' = 2 ^ m - 1 + 2 * cntBelow m A (valL r + 1) := by
      rw [cntBelow_succ m A r hr]
      simp only [c'']
      split_ifs with hA
      · rw [valL_incL _ hc2, valL_incL _ hc1, hv]
        generalize 2 ^ m = M at *
        omega
      · rw [hv]; simp
    by_cases hf : false ∈ r
    · simp only [hf, ↓reduceIte] at h₁
      have hv' := valL_incL r hf
      obtain ⟨o₂, c', h₂, hc', hv₂⟩ := ih (incL r) c'' o₁ (by rw [length_incL, hr]) hlen''
        (by rw [hv']; omega) (by rw [hv']; exact hval'')
      exact ⟨o₂, c', h₁.trans h₂, hc', hv₂⟩
    · simp only [hf, ↓reduceIte] at h₁
      have hv' := valL_of_all r hf
      rw [incL_of_all r hf, hr] at h₁
      rw [hr] at hv'
      exact ⟨o₁, c'', h₁, hlen'', by rw [hval'', hv']⟩

private theorem fin_phase (b m : ℕ) (x c : List Bool) (hc : c.length = m + 2) (o : Option Bool)
    (hb : x.length + m + (m + 2) ≤ b) :
    ∃ y, Relation.ReflTransGen (OStep eRi eRo ePi b)
      (ocfg .fin R.initialState P.initialState o false (sM x (List.replicate m false) c)) y ∧
      y.l = none ∧ y.var.2.2.2 = decide (2 ^ (m + 1) ≤ valL c) := by
  have hs : (sM x (List.replicate m false) c : Stk R P).Bnd b :=
    Stk.bnd_mk (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (by omega) (by simp; omega)
      (by omega) (Nat.zero_le _)
  obtain ⟨o₁, h₁⟩ := fin_loop eRi eRo ePi b c _ R.initialState P.initialState o false rfl hs
  have hs' : ((sM x (List.replicate m false) c : Stk R P).set .Cnt []).Bnd b :=
    Stk.bnd_set hs _ (Nat.zero_le _)
  refine ⟨_, h₁.tail (ostep eRi eRo ePi b (c := ⟨none, (R.initialState, P.initialState, none,
    c.getLastD false), ((sM x (List.replicate m false) c : Stk R P).set .Cnt []).f⟩)
    (by rw [pop_empty eRi eRo ePi rfl _ _ rfl]; rfl) (Stk.bnd_f hs')), rfl, ?_⟩
  change c.getLastD false = _
  rw [← getLast_eq c m hc]
  obtain ⟨c₀, c₁, rfl⟩ : ∃ c₀ c₁, c = c₀ :: c₁ := by
    cases c with
    | nil => simp at hc
    | cons c₀ c₁ => exact ⟨c₀, c₁, rfl⟩
  rw [List.getLastD_cons, List.getLast_eq_getLastD]

/-! #### The whole run -/

private theorem valL_append_ff (l : List Bool) : valL (l ++ [false, false]) = valL l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [valL, ih]

private theorem outer_run (b TP TR m : ℕ) (x : List Bool) (A : List Bool → Bool)
    (outP : List (P.Γ P.k₁)) (hout : outP.length = 3 * m) (n : ℕ) (hn : n ≤ TP)
    (hrunP : (flip bind P.step)^[n] (some (initList P (x.flatMap (encP ePi)))) =
      some (haltList P outP))
    (hR : ∀ r : List Bool, r.length = m → ∃ n ≤ TR,
      (flip bind R.step)^[n] (some (initList R ((encXR x r).map eRi.symm))) =
        some (haltList R [eRo.symm (A r)]))
    (hb1 : 3 * x.length + TM2Composition.pushBound P * TP ≤ b)
    (hb2 : 6 * x.length + 1 + 3 * m + TM2Composition.pushBound R * TR ≤ b)
    (hb3 : x.length + m + (m + 2) ≤ b) :
    ∃ y, Relation.ReflTransGen (BStep (oprog eRi eRo ePi) b)
      ⟨some (oprog eRi eRo ePi).l₀, (oprog eRi eRo ePi).v₀, initStk (oprog eRi eRo ePi) x⟩ y ∧
      y.l = none ∧ (oprog eRi eRo ePi).out y.var = decide (2 ^ m < 2 * cntBelow m A (2 ^ m)) := by
  have hinit : (⟨some (oprog eRi eRo ePi).l₀, (oprog eRi eRo ePi).v₀,
      initStk (oprog eRi eRo ePi) x⟩ : TM2.Cfg (OΓ R P) (OΛ R P) (Oσ R P)) =
      ocfg .pMove R.initialState P.initialState none false (s0 x) := by
    simp only [ocfg]
    congr 1
    funext k
    rcases k with k | k | a
    · simp [initStk, oprog, Stk.f, s0]
    · simp [initStk, oprog, Stk.f, s0]
    · cases a <;> simp [initStk, oprog, Stk.f, s0]
  obtain ⟨o₁, h₁⟩ := prep eRi eRo ePi b TP m x outP hout n hn hrunP hb1 (by omega)
  obtain ⟨o₂, c', h₂, hc', hv'⟩ := main_loop eRi eRo ePi b TR m x A hR hb2 hb3 (2 ^ m)
    (List.replicate m false) (List.replicate m true ++ [false, false]) o₁ (by simp) (by simp)
    (by rw [valL_replicate_false]; simp)
    (by
      rw [valL_append_ff, valL_replicate_false, cntBelow_zero]
      have := valL_replicate_true m
      omega)
  obtain ⟨y, h₃, hy, hyv⟩ := fin_phase eRi eRo ePi b m x c' hc' o₂ hb3
  refine ⟨y, by rw [hinit]; exact (h₁.trans h₂).trans h₃, hy, ?_⟩
  change y.var.2.2.2 = _
  rw [hyv, hv', pow_succ]
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  generalize 2 ^ m = M at *
  by_cases h : M < 2 * cntBelow m A M
  · rw [decide_eq_true h, decide_eq_true (by omega)]
  · rw [decide_eq_false h, decide_eq_false (by omega)]

private theorem bitEncode_list' (x : List Bool) :
    (BitstringEncoding.toEncoding (α := List Bool)).encode x =
      x.flatMap (fun b => [true, b, false]) := by
  change (((x.map BitstringEncoding.bitEncode).map BitstringEncoding.delimit).flatten) = _
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons] at ih ⊢
    rw [ih]
    rfl

private theorem delimit_eq' (l : List Bool) :
    BitstringEncoding.delimit l = l.flatMap (fun c => [true, c]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [BitstringEncoding.delimit, ih]

private theorem bitEncode_pair' (x r : List Bool) :
    (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, r) = encXR x r := by
  change BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
      BitstringEncoding.bitEncode r = _
  rw [show BitstringEncoding.bitEncode x = _ from bitEncode_list' x,
    show BitstringEncoding.bitEncode r = _ from bitEncode_list' r, delimit_eq']
  simp only [encXR, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.append_assoc]

private theorem pp_mem {L : DecisionProblem} (hL : L ∈ PP) :
    langOf L ∈ Cslib.Turing.MultiTapeTM.Classes.PSPACE := by
  obtain ⟨p, Rf, hRp, hLR⟩ := hL
  obtain ⟨MR⟩ := hRp
  obtain ⟨MP⟩ := PHCollapse.polySize p
  let B : Polynomial ℕ := Polynomial.C 6 * Polynomial.X + Polynomial.C 3 * p + Polynomial.C 3 +
    Polynomial.C (TM2Composition.pushBound MP.tm) * MP.time.comp (Polynomial.C 3 * Polynomial.X) +
    Polynomial.C (TM2Composition.pushBound MR.tm) *
      MR.time.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 3 * p + Polynomial.C 1)
  have hBe : ∀ n, B.eval n = 6 * n + 3 * p.eval n + 3 +
      TM2Composition.pushBound MP.tm * MP.time.eval (3 * n) +
      TM2Composition.pushBound MR.tm * MR.time.eval (6 * n + 3 * p.eval n + 1) := by
    intro n
    simp [B, Polynomial.eval_comp]
  refine sim_pspace (oprog MR.inputAlphabet MR.outputAlphabet MP.inputAlphabet) L B
    (fun n => by rw [hBe]; omega) (fun w => ?_)
  -- the run of the size machine
  obtain ⟨⟨stP, hPrun⟩, hPle⟩ := MP.outputsFun w
  have hencw : (BitstringEncoding.toEncoding (α := List Bool)).encode w =
      w.flatMap (fun b => [true, b, false]) := bitEncode_list' w
  have hlenw : (w.flatMap (fun b => [true, b, false])).length = 3 * w.length :=
    length_flatMap_const (fun _ => rfl)
  have hinP : List.map MP.inputAlphabet.invFun
      ((BitstringEncoding.toEncoding (α := List Bool)).encode w) =
        w.flatMap (encP MP.inputAlphabet) := by
    rw [hencw, List.map_flatMap]
    rfl
  set outP := List.map MP.outputAlphabet.invFun
    ((BitstringEncoding.toEncoding (α := List Bool)).encode
      (List.replicate (p.eval w.length) false))
  have hout : outP.length = 3 * (p.eval w.length) := by
    simp only [outP, List.length_map]
    rw [show (BitstringEncoding.toEncoding (α := List Bool)).encode
        (List.replicate (p.eval w.length) false) = _
      from bitEncode_list' _, length_flatMap_const (k := 3) (fun _ => rfl)]
    simp
  rw [hinP] at hPrun
  change stP ≤ MP.time.eval _ at hPle
  rw [hencw, hlenw] at hPle
  -- the runs of the verifier
  have hR : ∀ r : List Bool, r.length = p.eval w.length →
      ∃ n ≤ MR.time.eval (6 * w.length + 3 * p.eval w.length + 1),
      (flip bind MR.tm.step)^[n] (some (initList MR.tm
        ((encXR w r).map MR.inputAlphabet.symm))) =
        some (haltList MR.tm [MR.outputAlphabet.symm (Rf (w, r))]) := by
    intro r hr
    obtain ⟨⟨stR, hQrun⟩, hQle⟩ := MR.outputsFun (w, r)
    refine ⟨stR, ?_, ?_⟩
    · change stR ≤ MR.time.eval _ at hQle
      rw [bitEncode_pair', length_encXR, hr] at hQle
      convert hQle using 2
      ring
    · rw [bitEncode_pair'] at hQrun
      exact hQrun
  obtain ⟨y, hy, hyl, hyv⟩ := outer_run MR.inputAlphabet MR.outputAlphabet MP.inputAlphabet
    (B.eval w.length) (MP.time.eval (3 * w.length))
    (MR.time.eval (6 * w.length + 3 * p.eval w.length + 1)) (p.eval w.length)
    w (fun r => Rf (w, r)) outP hout stP hPle hPrun hR
    (by rw [hBe]; omega) (by rw [hBe]; omega) (by rw [hBe]; omega)
  refine ⟨y, hy, hyl, ?_⟩
  rw [hyv, cntBelow_top]
  obtain ⟨h1, h2⟩ := hLR w
  cases hLw : L w
  · exact decide_eq_false (by have := h2 hLw; omega)
  · exact decide_eq_true (h1 hLw)

end Outer

/-- **PP is contained in PSPACE.** Every decision problem in PP, the class of decision problems
decided with unbounded error in probabilistic polynomial time, belongs to PSPACE.

Source: J. Gill, "Computational complexity of probabilistic
Turing machines" (1977); S. Arora and B. Barak, Computational Complexity: A Modern
Approach, 2009 (PP ⊆ PSPACE). -/
public theorem pp_subset_pspace :
    PP ⊆ PSPACE :=
  fun _ hL => pp_mem hL

end

end MetaMathlibExt.Complexity.KeyTheorems.PPSubsetPSPACE
