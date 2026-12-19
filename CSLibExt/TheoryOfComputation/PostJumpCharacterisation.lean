/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The fuel arguments for oracle codes are adapted from `Mathlib/Computability/PartrecCode.lean`:
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Mario Carneiro
-/

module

public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy
public import CSLibExt.Computability.Decidability.Degrees
public import Mathlib.Logic.Function.Iterate

/-!
# Post's theorem: `Δₙ₊₁` sets and the jump

A set of naturals is in `Δₙ₊₁` iff it is Turing reducible to the `n`-th
jump of the empty set (`Cslib.PostJumpCharacterisationWanted.post_jump`).

The proof shows by induction on `n` that `Σₙ₊₁` is the class of projections of
sets reducible to the `n`-th jump. It uses a compositional semantics for oracle
codes, which gives every relatively recursive function an oracle code. It also
uses the use principle for bounded evaluation, which makes evaluation relative
to a finite table of the oracle primitive recursive.

Source: Soare, *Recursively Enumerable Sets and Degrees*, Ch. I, Theorem 4.5;
Rogers, *Theory of Recursive Functions and Effective Computability*, §13.4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.PostJumpCharacterisationWanted

open Cslib.Decidability
open scoped Computability

/-! ### Compositional semantics of oracle codes -/

private def oeval (o : ℕ → Option ℕ) : OracleCode → ℕ →. ℕ
  | .zero => pure 0
  | .succ => Nat.succ
  | .left => ↑fun n : ℕ => n.unpair.1
  | .right => ↑fun n : ℕ => n.unpair.2
  | .pair cf cg => fun n => Nat.pair <$> oeval o cf n <*> oeval o cg n
  | .comp cf cg => fun n => oeval o cg n >>= oeval o cf
  | .prec cf cg =>
    Nat.unpaired fun a n =>
      n.rec (oeval o cf a) fun y IH => do
        let i ← IH
        oeval o cg (Nat.pair a (Nat.pair y i))
  | .rfind cf =>
    Nat.unpaired fun a m =>
      (Nat.rfind fun n => (fun m => m = 0) <$> oeval o cf (Nat.pair a (n + m))).map (· + m)
  | .oracle => fun n => (o n : Part ℕ)

private theorem oevaln_mono {o : ℕ → Option ℕ} :
    ∀ {k₁ k₂ c n x}, k₁ ≤ k₂ → x ∈ oracleEvaln o k₁ c n → x ∈ oracleEvaln o k₂ c n
  | 0, k₂, c, n, x, _, h => by simp [oracleEvaln] at h
  | k + 1, k₂ + 1, c, n, x, hl, h => by
    have hl' := Nat.le_of_succ_le_succ hl
    have :
      ∀ {k k₂ n x : ℕ} {o₁ o₂ : Option ℕ},
        k ≤ k₂ → (x ∈ o₁ → x ∈ o₂) →
          x ∈ do { guard (n ≤ k); o₁ } → x ∈ do { guard (n ≤ k₂); o₂ } := by
      simp only [Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
        exists_and_left, exists_const, and_imp]
      introv h h₁ h₂ h₃
      exact ⟨le_trans h₂ h, h₁ h₃⟩
    simp only [Option.mem_def] at h ⊢
    induction c generalizing x n <;> rw [oracleEvaln] at h ⊢ <;> refine this hl' (fun h => ?_) h
    on_goal 1 2 3 4 => exact h
    case pair cf cg hf hg _ =>
      simp only [Seq.seq, Option.map_eq_map, Option.mem_def, Option.bind_eq_some_iff,
        Option.map_eq_some_iff, exists_exists_and_eq_and] at h ⊢
      exact h.imp fun a => And.imp (hf _ _) <| Exists.imp fun b => And.imp_left (hg _ _)
    case comp cf cg hf hg _ =>
      simp only [bind, Option.mem_def, Option.bind_eq_some_iff] at h ⊢
      exact h.imp fun a => And.imp (hg _ _) (hf _ _)
    case prec cf cg hf hg _ =>
      revert h
      simp only [Nat.unpaired, bind, Option.mem_def]
      induction n.unpair.2 with
      | zero => apply hf
      | succ _ _ =>
        simp only [Option.bind_eq_some_iff, forall_exists_index, and_imp]
        exact fun y h₁ h₂ ↦ ⟨y, oevaln_mono hl' h₁, hg _ _ h₂⟩
    case rfind cf hf _ =>
      simp only [Nat.unpaired, bind, Nat.pair_unpair, Option.pure_def, Option.mem_def,
        Option.bind_eq_some_iff] at h ⊢
      refine h.imp fun x => And.imp (hf _ _) ?_
      by_cases x0 : x = 0 <;> simp only [x0, ↓reduceIte, Option.some.injEq, imp_self]
      exact oevaln_mono hl'
    case oracle => exact h

set_option backward.isDefEq.respectTransparency false in
private theorem oevaln_sound {o : ℕ → Option ℕ} :
    ∀ {k c n x}, x ∈ oracleEvaln o k c n → x ∈ oeval o c n
  | 0, _, n, x, h => by simp [oracleEvaln] at h
  | k + 1, c, n, x, h => by
    induction c generalizing x n <;>
    simp only [oeval, oracleEvaln, Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff,
      Option.guard_eq_some', exists_const] at h ⊢
    case zero => simpa [pure, PFun.pure] using h.2.symm
    case succ => simpa using h.2.symm
    case left => simpa using h.2.symm
    case right => simpa using h.2.symm
    case pair cf cg hf hg =>
      simp_rw [Seq.seq, Option.bind_eq_some_iff, Option.map_eq_map, Option.map_eq_some_iff,
        exists_exists_and_eq_and] at h
      simp_rw [Seq.seq, Part.map_eq_map, Part.bind_map, Part.mem_bind_iff, Part.mem_map_iff]
      obtain ⟨_, ⟨y, ef, z, eg, rfl⟩⟩ := h
      exact ⟨_, hf _ _ ef, _, hg _ _ eg, rfl⟩
    case comp cf cg hf hg =>
      simp only [Part.bind_eq_bind, Part.mem_bind_iff]
      obtain ⟨_, ⟨y, eg, ef⟩⟩ := h
      exact ⟨_, hg _ _ eg, hf _ _ ef⟩
    case prec cf cg hf hg =>
      simp only [Nat.unpaired, Part.bind_eq_bind] at h ⊢
      obtain ⟨_, h⟩ := h
      revert h
      induction n.unpair.2 generalizing x with
      | zero =>
        simp only [Nat.rec_zero]
        apply hf
      | succ m IH =>
        simp only [Option.bind_eq_some_iff, Part.mem_bind_iff, forall_exists_index, and_imp]
        refine fun y h₁ h₂ ↦ ⟨y, IH _ ?_, hg _ _ h₂⟩
        have := oevaln_mono k.le_succ h₁
        simp only [oracleEvaln, Nat.unpaired, Nat.unpair_pair, Option.bind_eq_bind,
          Option.mem_def, Option.bind_eq_some_iff, Option.guard_eq_some', exists_const] at this
        exact this.2
    case rfind cf hf =>
      simp only [Part.map_eq_map, Part.mem_map_iff, Nat.mem_rfind]
      obtain ⟨_, ⟨m, h₁, h₂⟩⟩ := h
      split_ifs at h₂ with m0
      · exact ⟨0, ⟨by simpa [m0] using hf _ _ h₁, fun {m} ↦ (Nat.not_lt_zero _).elim⟩,
          by simpa using h₂⟩
      · have := oevaln_sound h₂
        simp only [oeval, Part.map_eq_map, Part.mem_map_iff, Nat.mem_rfind] at this
        rcases this with ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
        refine
          ⟨y + 1, ⟨by simpa [add_comm, add_left_comm] using hy₁, fun {i} im => ?_⟩, by
            simp [add_comm, add_left_comm]⟩
        rcases i with - | i
        · exact ⟨m, by simpa using hf _ _ h₁, by simp [m0]⟩
        · rcases hy₂ (Nat.lt_of_succ_lt_succ im) with ⟨z, hz, z0⟩
          exact ⟨z, by simpa [add_comm, add_left_comm] using hz, by simp [z0]⟩
    case oracle => exact Part.mem_coe.2 h.2

set_option backward.isDefEq.respectTransparency false in
private theorem oevaln_complete {o : ℕ → Option ℕ} {c n x} :
    x ∈ oeval o c n ↔ ∃ k, x ∈ oracleEvaln o k c n := by
  refine ⟨fun h => ?_, fun ⟨k, h⟩ => oevaln_sound h⟩
  rsuffices ⟨k, h⟩ : ∃ k, x ∈ oracleEvaln o (k + 1) c n
  · exact ⟨k + 1, h⟩
  induction c generalizing n x with
  | pair cf cg hf hg =>
    simp only [oeval, Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff,
      oracleEvaln, Option.map_eq_map, Option.bind_eq_bind, Option.mem_def,
      Option.bind_eq_some_iff, Option.guard_eq_some', Option.map_eq_some_iff,
      exists_exists_and_eq_and, exists_const] at h ⊢
    obtain ⟨x, hx, y, hy, rfl⟩ := h; obtain ⟨k₁, hk₁⟩ := hf hx; obtain ⟨k₂, hk₂⟩ := hg hy
    exact ⟨max k₁ k₂, ⟨le_max_of_le_left <| Nat.le_of_lt_succ <| oracleEvaln_bound hk₁, _,
      oevaln_mono (Nat.succ_le_succ <| le_max_left _ _) hk₁, _,
      oevaln_mono (Nat.succ_le_succ <| le_max_right _ _) hk₂, rfl⟩⟩
  | comp cf cg hf hg =>
    simp only [oeval, Part.bind_eq_bind, Part.mem_bind_iff, oracleEvaln, Option.bind_eq_bind,
      Option.mem_def, Option.bind_eq_some_iff, Option.guard_eq_some', exists_const] at h ⊢
    obtain ⟨y, hy, hx⟩ := h; obtain ⟨k₁, hk₁⟩ := hg hy; obtain ⟨k₂, hk₂⟩ := hf hx
    exact ⟨max k₁ k₂, ⟨le_max_of_le_left <| Nat.le_of_lt_succ <| oracleEvaln_bound hk₁, _,
      oevaln_mono (Nat.succ_le_succ <| le_max_left _ _) hk₁,
      oevaln_mono (Nat.succ_le_succ <| le_max_right _ _) hk₂⟩⟩
  | prec cf cg hf hg =>
    simp only [oeval, Nat.unpaired, oracleEvaln, Option.bind_eq_bind, Option.mem_def,
      Option.bind_eq_some_iff, Option.guard_eq_some', exists_const] at h ⊢
    revert h
    generalize n.unpair.1 = n₁; generalize n.unpair.2 = n₂
    induction n₂ generalizing x n with
    | zero =>
      intro h
      obtain ⟨k, hk⟩ := hf h
      exact ⟨_, le_max_left _ _, oevaln_mono (Nat.succ_le_succ <| le_max_right _ _) hk⟩
    | succ m IH =>
      simp only [Part.bind_eq_bind, Part.mem_bind_iff, forall_exists_index, and_imp,
        Option.bind_eq_some_iff]
      intro y hy hx
      rcases IH hy with ⟨k₁, nk₁, hk₁⟩
      rcases hg hx with ⟨k₂, hk₂⟩
      refine
        ⟨(max k₁ k₂).succ,
          Nat.le_succ_of_le <| le_max_of_le_left <|
            le_trans (le_max_left _ (Nat.pair n₁ m)) nk₁, y,
          oevaln_mono (Nat.succ_le_succ <| le_max_left _ _) ?_,
          oevaln_mono (Nat.succ_le_succ <| Nat.le_succ_of_le <| le_max_right _ _) hk₂⟩
      simp only [oracleEvaln.eq_8, bind, Nat.unpaired, Nat.unpair_pair, Option.mem_def,
        Option.bind_eq_some_iff, Option.guard_eq_some', exists_and_left, exists_const]
      exact ⟨le_trans (le_max_right _ _) nk₁, hk₁⟩
  | rfind cf hf =>
    simp only [oeval, Part.map_eq_map, Part.mem_map_iff, Nat.mem_rfind,
      decide_eq_false_iff_not] at h ⊢
    rcases h with ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    suffices ∃ k, y + n.unpair.2 ∈ oracleEvaln o (k + 1) (.rfind cf)
        (Nat.pair n.unpair.1 n.unpair.2) by
      simpa [oracleEvaln, Option.bind_eq_some_iff]
    revert hy₁ hy₂
    generalize n.unpair.2 = m
    intro hy₁ hy₂
    induction y generalizing m with simp only [oracleEvaln, Nat.unpair_pair, Option.bind_eq_bind,
      Option.mem_def, Option.bind_eq_some_iff, Option.guard_eq_some', exists_const]
    | zero =>
      simp only [zero_add, decide_eq_true_eq, exists_eq_right] at hy₁
      rcases hf hy₁ with ⟨k, hk⟩
      exact ⟨_, Nat.le_of_lt_succ <| oracleEvaln_bound hk, _, hk, by simp⟩
    | succ y IH =>
      rcases hy₂ (Nat.succ_pos _) with ⟨a, ha, a0⟩
      rcases hf ha with ⟨k₁, hk₁⟩
      rcases IH m.succ (by simpa [Nat.succ_eq_add_one, add_comm, add_left_comm] using hy₁)
        fun {i} hi ↦ by
          simpa [Nat.succ_eq_add_one, add_comm, add_left_comm] using
            hy₂ (Nat.succ_lt_succ hi) with ⟨k₂, hk₂⟩
      use (max k₁ k₂).succ
      rw [zero_add] at hk₁
      use Nat.le_succ_of_le <| le_max_of_le_left <| Nat.le_of_lt_succ <| oracleEvaln_bound hk₁
      use a
      use oevaln_mono (Nat.succ_le_succ <| Nat.le_succ_of_le <| le_max_left _ _) hk₁
      simpa [a0, add_comm, add_left_comm] using
        oevaln_mono (Nat.succ_le_succ <| le_max_right _ _) hk₂
  | oracle =>
    refine ⟨n, ?_⟩
    simp only [oeval, Part.mem_coe] at h
    simp [oracleEvaln, h]
  | _ =>
    simp only [oeval, oracleEvaln, pure, PFun.pure, PFun.coe_val, Part.mem_some_iff,
      Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff, Option.guard_eq_some',
      Option.some.injEq, exists_const, exists_and_right] at h ⊢
    exact ⟨⟨_, le_rfl⟩, h.symm⟩

private theorem oracleEval_eq_oeval (o : ℕ → Option ℕ) (c : OracleCode) (n : ℕ) :
    oracleEval o c n = oeval o c n := by
  ext x
  rw [oracleEval, Nat.rfindOpt_mono (fun h hx => oevaln_mono h hx)]
  exact oevaln_complete.symm

/-! ### The use principle -/

private theorem oracleEvaln_congr {o o' : ℕ → Option ℕ} (k : ℕ) (h : ∀ m < k, o m = o' m)
    (c : OracleCode) (n : ℕ) : oracleEvaln o k c n = oracleEvaln o' k c n := by
  induction k generalizing c n with
  | zero => simp only [oracleEvaln]
  | succ k ih =>
    have ih' := ih (fun m hm => h m (by omega))
    induction c generalizing n with
    | zero | succ | left | right => simp only [oracleEvaln]
    | oracle =>
      by_cases hn : n ≤ k
      · simp [oracleEvaln, hn, h n (by omega)]
      · simp [oracleEvaln, hn]
    | pair cf cg hf hg => simp only [oracleEvaln, hf, hg]
    | comp cf cg hf hg => simp only [oracleEvaln, hf, hg]
    | prec cf cg hf hg => simp only [oracleEvaln, hf, hg, ih']
    | rfind cf hf => simp only [oracleEvaln, hf, ih']

/-! ### Bounded evaluation is primitive recursive uniformly in the oracle -/

private abbrev Table := List (List (Option ℕ))

private def lookup (t : Table) (k c n : ℕ) : Option ℕ := do
  let row ← t[Nat.pair k c]?
  (row[n]?).join

private def entry (o : ℕ → Option ℕ) (t : Table) (k c n : ℕ) : Option ℕ :=
  let tag := c.unpair.1
  let pay := c.unpair.2
  let f := pay.unpair.1
  let g := pay.unpair.2
  let a := n.unpair.1
  let m := n.unpair.2
  if tag = 0 then some 0 else if tag = 1 then some n.succ
  else if tag = 2 then some a else if tag = 3 then some m
  else if tag = 4 then (lookup t k f n).bind fun x => (lookup t k g n).map (Nat.pair x)
  else if tag = 5 then (lookup t k g n).bind fun x => lookup t k f x
  else if tag = 6 then
    if m = 0 then lookup t k f a else
      (lookup t k.pred c (Nat.pair a m.pred)).bind fun i =>
        lookup t k g (Nat.pair a (Nat.pair m.pred i))
  else if tag = 7 then (lookup t k pay n).bind fun x =>
    if x = 0 then some m else lookup t k.pred c (Nat.pair a m.succ)
  else o n

private theorem prLookup {α : Type*} [Primcodable α] {t : α → Table} {k c n : α → ℕ}
    (ht : Primrec t) (hk : Primrec k) (hc : Primrec c) (hn : Primrec n) :
    Primrec fun z => lookup (t z) (k z) (c z) (n z) :=
  Primrec.option_bind (Primrec.list_getElem?.comp ht (Primrec₂.natPair.comp hk hc))
    (Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd (hn.comp Primrec.fst))
      Primrec.snd.to₂).to₂

private theorem prEntry {α β : Type*} [Primcodable α] [Primcodable β]
    {O : β → ℕ → Option ℕ} (ho : Primrec₂ O) {b : α → β} (hb : Primrec b)
    {t : α → Table} {k c n : α → ℕ} (ht : Primrec t) (hk : Primrec k) (hc : Primrec c)
    (hn : Primrec n) : Primrec fun z => entry (O (b z)) (t z) (k z) (c z) (n z) := by
  have tag := Primrec.fst.comp (Primrec.unpair.comp hc)
  have pay := Primrec.snd.comp (Primrec.unpair.comp hc)
  have f := Primrec.fst.comp (Primrec.unpair.comp pay)
  have g := Primrec.snd.comp (Primrec.unpair.comp pay)
  have a := Primrec.fst.comp (Primrec.unpair.comp hn)
  have m := Primrec.snd.comp (Primrec.unpair.comp hn)
  have test (i : ℕ) := Primrec.eq.comp tag (Primrec.const i)
  refine Primrec.ite (test 0) (.const _)
    (Primrec.ite (test 1) (Primrec.option_some.comp (Primrec.succ.comp hn)) ?_)
  refine Primrec.ite (test 2) (Primrec.option_some.comp a)
    (Primrec.ite (test 3) (Primrec.option_some.comp m) ?_)
  refine Primrec.ite (test 4) (Primrec.option_bind (prLookup ht hk f hn) ?_) ?_
  · exact (Primrec.option_map ((prLookup ht hk g hn).comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  refine Primrec.ite (test 5) (Primrec.option_bind (prLookup ht hk g hn) ?_) ?_
  · exact (prLookup (ht.comp Primrec.fst) (hk.comp Primrec.fst) (f.comp Primrec.fst)
      Primrec.snd).to₂
  refine Primrec.ite (test 6) (Primrec.ite (Primrec.eq.comp m (.const 0))
    (prLookup ht hk f a) ?_) ?_
  · refine Primrec.option_bind (prLookup ht (Primrec.pred.comp hk) hc
      (Primrec₂.natPair.comp a (Primrec.pred.comp m))) ?_
    exact (prLookup (ht.comp Primrec.fst) (hk.comp Primrec.fst) (g.comp Primrec.fst)
      (Primrec₂.natPair.comp (a.comp Primrec.fst)
        (Primrec₂.natPair.comp ((Primrec.pred.comp m).comp Primrec.fst) Primrec.snd))).to₂
  refine Primrec.ite (test 7) (Primrec.option_bind (prLookup ht hk pay hn) ?_) (ho.comp hb hn)
  exact (Primrec.ite (Primrec.eq.comp Primrec.snd (.const 0))
    (Primrec.option_some.comp (m.comp Primrec.fst))
    ((prLookup ht (Primrec.pred.comp hk) hc
      (Primrec₂.natPair.comp a (Primrec.succ.comp m))).comp Primrec.fst)).to₂

private def row (o : ℕ → Option ℕ) (p : ℕ) : List (Option ℕ) :=
  (List.range p.unpair.1).map (oracleEvaln o p.unpair.1 (oracleCodeOfNat p.unpair.2))

private def nextRow (o : ℕ → Option ℕ) (t : Table) : Option (List (Option ℕ)) :=
  let k := t.length.unpair.1
  let c := encodeOracleCode (oracleCodeOfNat t.length.unpair.2)
  some ((List.range k).map fun n => entry o t k c n)

private theorem prNext {β : Type*} [Primcodable β] {O : β → ℕ → Option ℕ} (ho : Primrec₂ O) :
    Primrec₂ fun b t => nextRow (O b) t := by
  have p := Primrec.unpair.comp ((Primrec.list_length (α := List (Option ℕ))).comp
    (Primrec.snd (α := β)))
  have k := Primrec.fst.comp p
  have c := primrec_encodeOracleCode.comp (primrec_oracleCodeOfNat.comp (Primrec.snd.comp p))
  exact Primrec.option_some.comp (Primrec.list_map (Primrec.list_range.comp k)
    (prEntry ho (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
      (k.comp Primrec.fst) (c.comp Primrec.fst) Primrec.snd).to₂)

private theorem row_get (o : ℕ → Option ℕ) (k : ℕ) (c : OracleCode) (n : ℕ) :
    ((row o (Nat.pair k (encodeOracleCode c)))[n]?).join = oracleEvaln o k c n := by
  by_cases h : n < k
  · simp [row, List.getElem?_range h, oracleCodeOfNat_encode]
  · rw [List.getElem?_eq_none (by simpa [row] using Nat.le_of_not_gt h)]
    cases he : oracleEvaln o k c n with
    | none => rfl
    | some x => exact (h (oracleEvaln_bound he)).elim

private theorem lookup_correct (o : ℕ → Option ℕ) {p k : ℕ} {c : OracleCode}
    (h : Nat.pair k (encodeOracleCode c) < p) (n : ℕ) :
    lookup ((List.range p).map (row o)) k (encodeOracleCode c) n = oracleEvaln o k c n := by
  simp [lookup, List.getElem?_range h, row_get]

private theorem canonical_le (n : ℕ) : encodeOracleCode (oracleCodeOfNat n) ≤ n := by
  cases h : decodeOracleCode n with
  | none => simp [oracleCodeOfNat, h, encodeOracleCode, Nat.pair]
  | some c =>
    have he := decodeOracleCodeFuel_sound (n + 1) n.unpair.1 n.unpair.2 c h
    simp [oracleCodeOfNat, h, he]

private theorem entry_correct (o : ℕ → Option ℕ) (t : Table) (k : ℕ) (c : OracleCode) (n : ℕ)
    (hn : n ≤ k) (prior : ∀ i d,
      Nat.pair i (encodeOracleCode d) < Nat.pair (k + 1) (encodeOracleCode c) →
      ∀ j, lookup t i (encodeOracleCode d) j = oracleEvaln o i d j) :
    entry o t (k + 1) (encodeOracleCode c) n = oracleEvaln o (k + 1) c n := by
  have sub (i : ℕ) (hi : 1 ≤ i) (u v : ℕ) :
      u < Nat.pair i (Nat.pair u v) ∧ v < Nat.pair i (Nat.pair u v) :=
    ⟨(Nat.left_le_pair u v).trans_lt (pair_gt_snd_of_pos hi),
      (Nat.right_le_pair u v).trans_lt (pair_gt_snd_of_pos hi)⟩
  have less (d : OracleCode) (h : encodeOracleCode d < encodeOracleCode c) :=
    prior (k + 1) d (Nat.pair_lt_pair_right _ h)
  have prev := prior k c (Nat.pair_lt_pair_left _ k.lt_succ_self)
  cases c with
  | zero | succ | left | right | oracle => simp [entry, encodeOracleCode, oracleEvaln, hn]
  | pair f g =>
    obtain ⟨hf, hg⟩ := sub 4 (by decide) (encodeOracleCode f) (encodeOracleCode g)
    simp [entry, encodeOracleCode, oracleEvaln, hn, less f hf, less g hg]
    cases oracleEvaln o (k + 1) f n <;> cases oracleEvaln o (k + 1) g n <;> rfl
  | comp f g =>
    obtain ⟨hf, hg⟩ := sub 5 (by decide) (encodeOracleCode f) (encodeOracleCode g)
    simp [entry, encodeOracleCode, oracleEvaln, hn, less f hf, less g hg]
  | prec f g =>
    obtain ⟨hf, hg⟩ := sub 6 (by decide) (encodeOracleCode f) (encodeOracleCode g)
    cases h : n.unpair.2 <;>
      simp [entry, encodeOracleCode, oracleEvaln, hn, less f hf, less g hg, Nat.unpaired, h,
        ← prev]
  | rfind f =>
    have hf : encodeOracleCode f < encodeOracleCode (.rfind f) :=
      pair_gt_snd_of_pos (by decide : 1 ≤ 7)
    simp [entry, encodeOracleCode, oracleEvaln, hn, Nat.unpaired, less f hf, ← prev]

private theorem prRow {β : Type*} [Primcodable β] {O : β → ℕ → Option ℕ} (ho : Primrec₂ O) :
    Primrec₂ fun b p => row (O b) p :=
  Primrec.nat_strong_rec _ (prNext ho) fun b p => by
    simp only [nextRow, List.length_map, List.length_range, row, Option.some.injEq]
    apply List.map_congr_left
    intro n hn
    have hn' := List.mem_range.mp hn
    cases hk : p.unpair.1 with
    | zero => omega
    | succ k =>
      apply entry_correct _ _ _ _ _ (by omega)
      intro i d hi j
      apply lookup_correct
      rw [← Nat.pair_unpair p, hk]
      have mono : StrictMono (Nat.pair (k + 1)) := fun _ _ => Nat.pair_lt_pair_right _
      exact hi.trans_le (mono.monotone (canonical_le _))

private theorem oracleEvaln_primrec_param {β : Type*} [Primcodable β] {O : β → ℕ → Option ℕ}
    (ho : Primrec₂ O) :
    Primrec fun z : β × ((ℕ × OracleCode) × ℕ) => oracleEvaln (O z.1) z.2.1.1 z.2.1.2 z.2.2 := by
  let p (z : β × ((ℕ × OracleCode) × ℕ)) := Nat.pair z.2.1.1 (encodeOracleCode z.2.1.2)
  have hp : Primrec p := Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (primrec_encodeOracleCode.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  exact (Primrec.option_bind (Primrec.list_getElem?.comp ((prRow ho).comp Primrec.fst hp)
    (Primrec.snd.comp Primrec.snd)) Primrec.snd.to₂).of_eq fun ⟨b, ⟨k, c⟩, n⟩ =>
      row_get (O b) k c n

/-! ### Finite oracle tables -/

/-- The oracle read off a finite table of bits; positions past the end answer `0`. -/
private def lo (σ : List Bool) (m : ℕ) : Option ℕ := some (bif σ.getD m false then 1 else 0)

private theorem primrec_lo : Primrec₂ lo :=
  Primrec.option_some.comp (Primrec.cond (Primrec.list_getD false) (Primrec.const 1)
    (Primrec.const 0))

private theorem primrec_evalLo :
    Primrec fun z : List Bool × ((ℕ × OracleCode) × ℕ) =>
      oracleEvaln (lo z.1) z.2.1.1 z.2.1.2 z.2.2 :=
  oracleEvaln_primrec_param primrec_lo

/-- The total oracle of a set, as used in the definition of the jump. -/
private noncomputable def xo (X : ℕ → Prop) : ℕ → Option ℕ :=
  fun m ↦ @ite (Option ℕ) (X m) (Classical.propDecidable _) (some 1) (some 0)

/-- The table of the first `k` bits of a set. -/
private noncomputable def tbl (X : ℕ → Prop) (k : ℕ) : List Bool :=
  (List.range k).map fun i ↦ @decide (X i) (Classical.propDecidable _)

private theorem length_tbl (X : ℕ → Prop) (k : ℕ) : (tbl X k).length = k := by
  simp [tbl]

private theorem getD_tbl (X : ℕ → Prop) {k i : ℕ} (hi : i < k) :
    (tbl X k).getD i false = @decide (X i) (Classical.propDecidable _) := by
  simp [tbl, List.getD_eq_getElem?_getD, List.getElem?_range hi]

private theorem lo_tbl (X : ℕ → Prop) {k m : ℕ} (hm : m < k) : lo (tbl X k) m = xo X m := by
  classical
  rw [lo, getD_tbl X hm, xo]
  by_cases h : X m <;> simp [h]

private theorem lo_eq_xo_of_correct (X : ℕ → Prop) (σ : List Bool)
    (h : ∀ i < σ.length, (σ.getD i false = true ↔ X i)) {m : ℕ} (hm : m < σ.length) :
    lo σ m = xo X m := by
  classical
  have := h m hm
  by_cases hX : X m
  · rw [lo, xo, this.2 hX]
    simp [hX]
  · have h1 : σ.getD m false = false := by
      cases hb : σ.getD m false
      · rfl
      · exact absurd (this.1 hb) hX
    rw [lo, xo, h1]
    simp [hX]

private theorem coe_xo (X : ℕ → Prop) (n : ℕ) : (xo X n : Part ℕ) = charFun X n := by
  by_cases h : X n <;> simp [xo, charFun, h]

/-- Bounded halting of the `i`-th oracle program on input `i`, relative to `X`. -/
private def haltsBy (X : ℕ → Prop) (i w : ℕ) : Prop :=
  (oracleEvaln (xo X) w (oracleCodeOfNat i) i).isSome = true

private theorem jump_iff (X : ℕ → Prop) (i : ℕ) : Jump X i ↔ ∃ w, haltsBy X i w := by
  change (oracleEval (xo X) (oracleCodeOfNat i) i).Dom ↔ _
  rw [oracleEval, Nat.rfindOpt_dom]
  simp only [haltsBy, Option.isSome_iff_exists]
  rfl

private theorem haltsBy_tbl (X : ℕ → Prop) {i w B : ℕ} (hB : w ≤ B) :
    haltsBy X i w ↔ (oracleEvaln (lo (tbl X B)) w (oracleCodeOfNat i) i).isSome = true := by
  rw [haltsBy, oracleEvaln_congr w (fun m hm => (lo_tbl X (k := B) (by omega)).symm)]

/-! ### Relative computability -/

private theorem rin_of_computable {O : Set (ℕ →. ℕ)} {g : ℕ → ℕ} (hg : Computable g) :
    Nat.RecursiveIn O (fun n => Part.some (g n)) :=
  (Partrec.nat_iff.1 hg.partrec).recursiveIn

private theorem rin_map {O : Set (ℕ →. ℕ)} {f : ℕ →. ℕ} {g : ℕ → ℕ}
    (hf : Nat.RecursiveIn O f) (hg : Computable g) :
    Nat.RecursiveIn O (fun n => (f n).map g) :=
  (Nat.RecursiveIn.comp (rin_of_computable hg) hf).of_eq fun n => Part.bind_some_eq_map g (f n)

private theorem rin_precomp {O : Set (ℕ →. ℕ)} {f : ℕ →. ℕ} {g : ℕ → ℕ}
    (hf : Nat.RecursiveIn O f) (hg : Computable g) :
    Nat.RecursiveIn O (fun n => f (g n)) :=
  (Nat.RecursiveIn.comp hf (rin_of_computable hg)).of_eq fun n => Part.bind_some (g n) fun m => f m

private theorem rin_pairId {O : Set (ℕ →. ℕ)} {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) :
    Nat.RecursiveIn O (fun n => (f n).map (Nat.pair n)) :=
  (Nat.RecursiveIn.pair (rin_of_computable Computable.id) hf).of_eq fun n => by
    simp [Seq.seq]

private theorem rin_charFun {P X : ℕ → Prop} (h : charFun P ≤ᵀ charFun X) :
    Nat.RecursiveIn {charFun X} (charFun P) :=
  RecursiveIn.iff_nat.1 h

private theorem tr_of_rin {P X : ℕ → Prop} (h : Nat.RecursiveIn {charFun X} (charFun P)) :
    charFun P ≤ᵀ charFun X :=
  RecursiveIn.iff_nat.2 h

private theorem tr_precomp {A X : ℕ → Prop} (h : charFun A ≤ᵀ charFun X) {g : ℕ → ℕ}
    (hg : Computable g) : charFun (fun z => A (g z)) ≤ᵀ charFun X :=
  tr_of_rin ((rin_precomp (rin_charFun h) hg).of_eq fun _ => rfl)

private theorem tr_or {A B X : ℕ → Prop} (hA : charFun A ≤ᵀ charFun X)
    (hB : charFun B ≤ᵀ charFun X) : charFun (fun z => A z ∨ B z) ≤ᵀ charFun X := by
  refine tr_of_rin ((rin_map (Nat.RecursiveIn.pair (rin_charFun hA) (rin_charFun hB))
    (g := fun m => max m.unpair.1 m.unpair.2)
    (Primrec₂.comp Primrec.nat_max (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)).to_comp).of_eq fun z => ?_)
  by_cases ha : A z <;> by_cases hb : B z <;> simp [charFun, ha, hb, Seq.seq]

private theorem tr_not {P X : ℕ → Prop} (h : charFun P ≤ᵀ charFun X) :
    charFun (fun x => ¬P x) ≤ᵀ charFun X :=
  (turingEquivalent_charFun_not P).1.trans h

private theorem tr_of_not {P X : ℕ → Prop} (h : charFun (fun x => ¬P x) ≤ᵀ charFun X) :
    charFun P ≤ᵀ charFun X := by
  simpa only [not_not] using tr_not h

/-- The search predicate for the least `n` with `D ⟨a, n⟩`. -/
private noncomputable def srchP (D : ℕ → Prop) (a : ℕ) : ℕ →. Bool :=
  fun n => Part.some (@decide (D (Nat.pair a n)) (Classical.propDecidable _))

/-- Unbounded search relative to an oracle. -/
private theorem rin_search {O : Set (ℕ →. ℕ)} {D : ℕ → Prop} (hD : Nat.RecursiveIn O (charFun D)) :
    Nat.RecursiveIn O (fun a => Nat.rfind (srchP D a)) := by
  have hg := rin_map hD (g := fun r => 1 - r)
    (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).to_comp
  refine (Nat.RecursiveIn.rfind hg).of_eq fun a => ?_
  congr 1
  funext n
  by_cases h : D (Nat.pair a n) <;> simp [srchP, charFun, h]

private theorem search_dom (D : ℕ → Prop) (a : ℕ) :
    (Nat.rfind (srchP D a)).Dom ↔ ∃ y, D (Nat.pair a y) := by
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨y, hy, -⟩
    exact ⟨y, by simpa [srchP] using hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by simpa [srchP] using hy, fun _ => trivial⟩

private theorem search_spec {D : ℕ → Prop} {a y : ℕ} (h : y ∈ Nat.rfind (srchP D a)) :
    D (Nat.pair a y) := by
  simpa [srchP] using Nat.rfind_spec h

/-! ### Every relatively recursive function has an oracle code -/

private theorem exists_code {X : ℕ → Prop} {f : ℕ →. ℕ} (hf : Nat.RecursiveIn {charFun X} f) :
    ∃ c : OracleCode, oeval (xo X) c = f := by
  induction hf with
  | zero => exact ⟨.zero, rfl⟩
  | succ => exact ⟨.succ, rfl⟩
  | left => exact ⟨.left, rfl⟩
  | right => exact ⟨.right, rfl⟩
  | oracle g hg =>
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact ⟨.oracle, funext fun n => coe_xo X n⟩
  | pair _ _ hf hg =>
    rcases hf with ⟨cf, rfl⟩; rcases hg with ⟨cg, rfl⟩
    exact ⟨.pair cf cg, rfl⟩
  | comp _ _ hf hg =>
    rcases hf with ⟨cf, rfl⟩; rcases hg with ⟨cg, rfl⟩
    exact ⟨.comp cf cg, rfl⟩
  | prec _ _ hf hg =>
    rcases hf with ⟨cf, rfl⟩; rcases hg with ⟨cg, rfl⟩
    exact ⟨.prec cf cg, rfl⟩
  | rfind _ hf =>
    rcases hf with ⟨cf, rfl⟩
    refine ⟨.comp (.rfind cf) (.pair (.pair .left .right) .zero), ?_⟩
    simp [oeval, Seq.seq, pure, PFun.pure, Part.map_id']
    rfl

/-! ### Finite tables of an oracle are computable from it -/

private theorem rin_tbl (X : ℕ → Prop) :
    Nat.RecursiveIn {charFun X} (fun k => Part.some (Encodable.encode (tbl X k))) := by
  let H : ℕ → ℕ := fun m => Encodable.encode
    (((Encodable.decode (α := List Bool) m.unpair.1.unpair.2.unpair.2).getD []) ++
      [decide (m.unpair.2 = 1)])
  have hH : Computable H := by
    refine Computable.encode.comp (Primrec.to_comp ?_)
    refine Primrec.list_append.comp (Primrec.option_getD.comp (Primrec.decode.comp ?_)
      (Primrec.const [])) (Primrec.list_cons.comp ?_ (Primrec.const []))
    · exact Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.fst.comp Primrec.unpair))))
    · exact Primrec.eq.decide.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 1)
  have hstep : Nat.RecursiveIn {charFun X} (fun q => ((charFun X (q.unpair.2.unpair.1)).map
      (Nat.pair q)).map H) :=
    rin_map (rin_pairId (rin_precomp (.oracle _ rfl)
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp)) hH
  have hprec := Nat.RecursiveIn.prec (Nat.RecursiveIn.zero (O := {charFun X})) hstep
  refine (rin_precomp hprec (g := fun k => Nat.pair 0 k)
    (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id).to_comp).of_eq fun k => ?_
  simp only [Nat.unpair_pair]
  induction k with
  | zero =>
    simp [tbl]
    rfl
  | succ k ih =>
    simp only at ih ⊢
    rw [ih]
    classical
    by_cases hk : X k <;>
      simp [H, hk, charFun, tbl, List.range_succ, Nat.unpair_pair, Encodable.encodek]

/-- A predicate computed from a bounded table of an oracle is reducible to the oracle. -/
private theorem tr_ofTbl (X : ℕ → Prop) {F : ℕ → List Bool → Bool} (hF : Computable₂ F)
    {b : ℕ → ℕ} (hb : Computable b) :
    charFun (fun m => F m (tbl X (b m)) = true) ≤ᵀ charFun X := by
  let G : ℕ → ℕ := fun q => bif F q.unpair.1
    ((Encodable.decode (α := List Bool) q.unpair.2).getD []) then 1 else 0
  have hG : Computable G :=
    Computable.cond (hF.comp (Computable.fst.comp Computable.unpair)
      (Computable.option_getD (Computable.decode.comp (Computable.snd.comp Computable.unpair))
        (Computable.const [])))
      (Computable.const 1) (Computable.const 0)
  refine tr_of_rin ((rin_map (rin_pairId (rin_precomp (rin_tbl X) hb)) hG).of_eq fun m => ?_)
  classical
  by_cases h : F m (tbl X (b m)) = true <;> simp [G, h, charFun, Encodable.encodek]

/-! ### The jump bounds relatively enumerable sets -/

private def constCode (x : ℕ) : OracleCode := (OracleCode.comp .succ)^[x] .zero

private def encConst (x : ℕ) : ℕ :=
  (fun e => Nat.pair 5 (Nat.pair (Nat.pair 1 0) e))^[x] (Nat.pair 0 0)

private theorem encode_constCode (x : ℕ) : encodeOracleCode (constCode x) = encConst x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    simp only [constCode, encConst, Function.iterate_succ_apply'] at ih ⊢
    rw [encodeOracleCode, ih]
    rfl

private theorem primrec_encConst : Primrec encConst :=
  Primrec.nat_iterate Primrec.id (Primrec.const _)
    (Primrec₂.natPair.comp (Primrec.const 5)
      (Primrec₂.natPair.comp (Primrec.const _) Primrec.snd)).to₂

private theorem oeval_constCode (o : ℕ → Option ℕ) (x n : ℕ) :
    oeval o (constCode x) n = Part.some x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    simp only [constCode, Function.iterate_succ_apply'] at ih ⊢
    simp only [oeval, ih]
    exact Part.bind_some x (fun n => Part.some (Nat.succ n))

private theorem jump_upper {X Q R : ℕ → Prop} (hR : charFun R ≤ᵀ charFun X)
    (hQ : ∀ x, Q x ↔ ∃ y, R (Nat.pair x y)) : charFun Q ≤ᵀ charFun (Jump X) := by
  obtain ⟨c, hc⟩ := exists_code (rin_search (rin_charFun hR))
  refine turingReducible_of_manyOneReducible
    ⟨fun x => Nat.pair 5 (Nat.pair (encodeOracleCode c) (encConst x)),
      (Primrec₂.natPair.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.const _) primrec_encConst)).to_comp, fun x => ?_⟩
  have henc : Nat.pair 5 (Nat.pair (encodeOracleCode c) (encConst x)) =
      encodeOracleCode (.comp c (constCode x)) := by
    rw [encodeOracleCode, encode_constCode]
  change Q x ↔ (oracleEval (xo X)
    (oracleCodeOfNat (Nat.pair 5 (Nat.pair (encodeOracleCode c) (encConst x))))
    (Nat.pair 5 (Nat.pair (encodeOracleCode c) (encConst x)))).Dom
  rw [henc, oracleCodeOfNat_encode, oracleEval_eq_oeval]
  simp only [oeval, oeval_constCode, Part.bind_eq_bind, Part.bind_some, hc]
  rw [search_dom, hQ]

/-- If a set and its complement are both enumerable relative to `X`, the set is reducible
to `X`. -/
private theorem tr_of_re_re {X P A B : ℕ → Prop} (hA : charFun A ≤ᵀ charFun X)
    (hB : charFun B ≤ᵀ charFun X) (hPA : ∀ x, P x ↔ ∃ y, A (Nat.pair x y))
    (hPB : ∀ x, ¬P x ↔ ∃ y, B (Nat.pair x y)) : charFun P ≤ᵀ charFun X := by
  have hs := rin_search (rin_charFun (tr_or hA hB))
  refine tr_of_rin ((Nat.RecursiveIn.comp (rin_charFun hA) (rin_pairId hs)).of_eq fun x => ?_)
  have hdom := (search_dom (fun z => A z ∨ B z) x).2 (by
    by_cases hx : P x
    · obtain ⟨y, hy⟩ := (hPA x).1 hx
      exact ⟨y, Or.inl hy⟩
    · obtain ⟨y, hy⟩ := (hPB x).1 hx
      exact ⟨y, Or.inr hy⟩)
  have hmem := Part.get_mem hdom
  generalize Part.get _ hdom = y at hmem
  have hspec := search_spec (D := fun z => A z ∨ B z) hmem
  rw [Part.eq_some_iff.2 hmem, Part.map_some]
  change Part.bind (Part.some (Nat.pair x y)) (fun n => charFun A n) = charFun P x
  rw [Part.bind_some]
  rcases hspec with h | h
  · rw [charFun_of_pos h, charFun_of_pos ((hPA x).2 ⟨_, h⟩)]
  · have hnP : ¬P x := (hPB x).2 ⟨_, h⟩
    have hnA : ¬A (Nat.pair x y) := fun hA' => hnP ((hPA x).2 ⟨y, hA'⟩)
    rw [charFun_of_neg hnA, charFun_of_neg hnP]

/-! ### Sets reducible to the jump are `∃∀` over sets reducible to the oracle -/

private theorem exists_bound {P : ℕ → Prop} {H : ℕ → ℕ → Prop} (k : ℕ)
    (h : ∀ i < k, P i → ∃ v, H i v) : ∃ W, ∀ i < k, P i → ∃ v ≤ W, H i v := by
  induction k with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨W, hW⟩ := ih (fun i hi => h i (by omega))
    by_cases hk : P k
    · obtain ⟨v, hv⟩ := h k (by omega) hk
      refine ⟨max W v, fun i hi hP => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · obtain ⟨u, hu, hu'⟩ := hW i hi hP
        exact ⟨u, hu.trans (le_max_left _ _), hu'⟩
      · exact ⟨v, le_max_right _ _, hv⟩
    · refine ⟨W, fun i hi hP => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hW i hi hP
      · exact absurd hP hk

/-- The computable check behind the use principle. The number `q` codes an input `z`, a
guessed table `σ` of the jump with a bound `W` on the halting times of its positive entries,
and a stage `w` at which its negative entries are checked; `τ` is a table of the oracle. -/
private def useCheck (c : OracleCode) (q : ℕ) (τ : List Bool) : Bool :=
  let σ := (Encodable.decode (α := List Bool) q.unpair.1.unpair.2.unpair.1).getD []
  decide (oracleEvaln (lo σ) σ.length c q.unpair.1.unpair.1 = some 1) &&
    ((List.range σ.length).all fun i => !σ.getD i false ||
      (List.range (q.unpair.1.unpair.2.unpair.2 + 1)).any fun v =>
        (oracleEvaln (lo τ) v (oracleCodeOfNat i) i).isSome) &&
    ((List.range σ.length).all fun i => σ.getD i false ||
      !(oracleEvaln (lo τ) q.unpair.2 (oracleCodeOfNat i) i).isSome)

private def useBound (q : ℕ) : ℕ := q.unpair.1.unpair.2.unpair.2 + q.unpair.2

private theorem primrec_useBound : Primrec useBound :=
  Primrec.nat_add.comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.fst.comp Primrec.unpair)))))
    (Primrec.snd.comp Primrec.unpair)

private theorem primrec_useCheck (c : OracleCode) : Primrec₂ (useCheck c) := by
  have hz : Primrec fun p : ℕ × List Bool => p.1.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
  have ht : Primrec fun p : ℕ × List Bool => p.1.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
  have hσ : Primrec fun p : ℕ × List Bool =>
      (Encodable.decode (α := List Bool) p.1.unpair.1.unpair.2.unpair.1).getD [] :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp ht)))
      (Primrec.const [])
  have hW : Primrec fun p : ℕ × List Bool => p.1.unpair.1.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp ht)
  have hw : Primrec fun p : ℕ × List Bool => p.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have hlen := Primrec.list_length.comp hσ
  have h1 : Primrec fun p : ℕ × List Bool =>
      decide (oracleEvaln (lo ((Encodable.decode (α := List Bool)
        p.1.unpair.1.unpair.2.unpair.1).getD []))
        ((Encodable.decode (α := List Bool) p.1.unpair.1.unpair.2.unpair.1).getD []).length
        c p.1.unpair.1.unpair.1 = some 1) :=
    Primrec.eq.decide.comp (primrec_evalLo.comp (Primrec.pair hσ (Primrec.pair
      (Primrec.pair hlen (Primrec.const c)) hz))) (Primrec.const (some 1))
  have hevτ : Primrec₂ fun (p : (ℕ × List Bool) × ℕ) (v : ℕ) =>
      (oracleEvaln (lo p.1.2) v (oracleCodeOfNat p.2) p.2).isSome :=
    Primrec.option_isSome.comp (primrec_evalLo.comp (Primrec.pair
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.pair Primrec.snd
        (primrec_oracleCodeOfNat.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst))))
  have hgetD : Primrec₂ fun (p : ℕ × List Bool) (i : ℕ) =>
      ((Encodable.decode (α := List Bool) p.1.unpair.1.unpair.2.unpair.1).getD []).getD i false :=
    (Primrec.list_getD false).comp (hσ.comp Primrec.fst) Primrec.snd
  have h2 := Primrec.list_all (Primrec.list_range.comp hlen)
    (Primrec.or.comp (Primrec.not.comp hgetD)
      (Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp (hW.comp Primrec.fst)))
        hevτ)).to₂
  have h3 := Primrec.list_all (Primrec.list_range.comp hlen)
    (Primrec.or.comp hgetD (Primrec.not.comp (hevτ.comp Primrec.id (hw.comp Primrec.fst)))).to₂
  exact (Primrec.and.comp (Primrec.and.comp h1 h2) h3).of_eq fun _ => rfl

private theorem useCheck_iff (X : ℕ → Prop) (c : OracleCode) (z t w : ℕ) (σ : List Bool)
    (hσ : (Encodable.decode (α := List Bool) t.unpair.1).getD [] = σ) :
    useCheck c (Nat.pair (Nat.pair z t) w) (tbl X (useBound (Nat.pair (Nat.pair z t) w))) =
        true ↔
      oracleEvaln (lo σ) σ.length c z = some 1 ∧
      (∀ i < σ.length, σ.getD i false = true → ∃ v ≤ t.unpair.2, haltsBy X i v) ∧
      (∀ i < σ.length, σ.getD i false = false → ¬haltsBy X i w) := by
  simp only [useCheck, useBound, Nat.unpair_pair, hσ, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true, and_assoc]
  refine and_congr Iff.rfl (and_congr (forall₂_congr fun i hi => ?_)
    (forall₂_congr fun i hi => ?_))
  · have key : ∀ v, v < t.unpair.2 + 1 →
        ((oracleEvaln (lo (tbl X (t.unpair.2 + w))) v (oracleCodeOfNat i) i).isSome = true ↔
          haltsBy X i v) := fun v hv => (haltsBy_tbl X (by omega)).symm
    constructor
    · rintro (h | ⟨v, hv, h⟩) hσi
      · rw [hσi] at h
        exact absurd h (by decide)
      · exact ⟨v, by omega, (key v hv).1 h⟩
    · intro h
      cases hb : σ.getD i false
      · exact Or.inl rfl
      · obtain ⟨v, hv, hv'⟩ := h hb
        exact Or.inr ⟨v, by omega, (key v (by omega)).2 hv'⟩
  · have key := haltsBy_tbl X (i := i) (w := w) (B := t.unpair.2 + w) (by omega)
    constructor
    · rintro (h | h) hσi hH
      · rw [hσi] at h
        exact absurd h (by decide)
      · rw [key] at hH
        simp [hH] at h
    · intro h
      cases hb : σ.getD i false
      · right
        have := h hb
        rw [key] at this
        simpa using this
      · exact Or.inl rfl

private theorem below_jump {X R : ℕ → Prop} (hR : charFun R ≤ᵀ charFun (Jump X)) :
    ∃ E : ℕ → Prop, charFun E ≤ᵀ charFun X ∧
      ∀ z, R z ↔ ∃ t, ∀ w, E (Nat.pair (Nat.pair z t) w) := by
  obtain ⟨c, hc⟩ := exists_code (rin_charFun hR)
  have hRk : ∀ z, R z ↔ ∃ k, oracleEvaln (xo (Jump X)) k c z = some 1 := fun z => by
    rw [← one_mem_charFun (p := R) (n := z), ← hc, oevaln_complete]
    rfl
  refine ⟨fun q => useCheck c q (tbl X (useBound q)) = true,
    tr_ofTbl X (primrec_useCheck c).to_comp primrec_useBound.to_comp, fun z => ?_⟩
  rw [hRk]
  constructor
  · rintro ⟨k, hk⟩
    have hlen : (tbl (Jump X) k).length = k := length_tbl _ _
    have hσi : ∀ i < k, (tbl (Jump X) k).getD i false = true ↔ Jump X i := fun i hi => by
      rw [getD_tbl _ hi]
      simp
    obtain ⟨W, hW⟩ := exists_bound (P := fun i => (tbl (Jump X) k).getD i false = true)
      (H := fun i v => haltsBy X i v) k
      (fun i hi h => (jump_iff X i).1 ((hσi i hi).1 h))
    refine ⟨Nat.pair (Encodable.encode (tbl (Jump X) k)) W, fun w => ?_⟩
    beta_reduce
    rw [useCheck_iff X c z _ w (tbl (Jump X) k) (by simp [Nat.unpair_pair, Encodable.encodek])]
    refine ⟨?_, ?_, ?_⟩
    · rw [hlen, oracleEvaln_congr k (fun m hm => lo_tbl _ hm)]
      exact hk
    · rw [hlen, Nat.unpair_pair]
      exact hW
    · intro i hi hfalse hH
      rw [hlen] at hi
      have hJ := (jump_iff X i).2 ⟨w, hH⟩
      rw [← hσi i hi, hfalse] at hJ
      exact Bool.false_ne_true hJ
  · rintro ⟨t, ht⟩
    have h' := fun w => (useCheck_iff X c z t w _ rfl).1 (ht w)
    have hcor : ∀ i < ((Encodable.decode (α := List Bool) t.unpair.1).getD []).length,
        (((Encodable.decode (α := List Bool) t.unpair.1).getD []).getD i false = true ↔
          Jump X i) := by
      intro i hi
      constructor
      · intro h
        obtain ⟨v, -, hv⟩ := (h' 0).2.1 i hi h
        exact (jump_iff X i).2 ⟨v, hv⟩
      · intro hJ
        obtain ⟨v, hv⟩ := (jump_iff X i).1 hJ
        cases hb : ((Encodable.decode (α := List Bool) t.unpair.1).getD []).getD i false
        · exact absurd hv ((h' v).2.2 i hi hb)
        · rfl
    refine ⟨((Encodable.decode (α := List Bool) t.unpair.1).getD []).length, ?_⟩
    rw [oracleEvaln_congr _ (fun m hm => (lo_eq_xo_of_correct (Jump X) _ hcor hm).symm)]
    exact (h' 0).1

/-! ### Closure properties of the arithmetical hierarchy -/

private theorem sigma_congr {n : ℕ} {P P' : ℕ → Prop} (h : IsSigma n P)
    (e : ∀ x, P x ↔ P' x) : IsSigma n P' := by
  have : P = P' := funext fun x => propext (e x)
  exact this ▸ h

private theorem pi_congr {n : ℕ} {P P' : ℕ → Prop} (h : IsPi n P)
    (e : ∀ x, P x ↔ P' x) : IsPi n P' := by
  have : P = P' := funext fun x => propext (e x)
  exact this ▸ h

private theorem compl_aux : ∀ n : ℕ,
    (∀ P : ℕ → Prop, IsSigma n P → IsPi n (fun x ↦ ¬ P x)) ∧
    (∀ P : ℕ → Prop, IsPi n P → IsSigma n (fun x ↦ ¬ P x)) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun _ hP ↦ ComputablePred.not hP, fun _ hP ↦ ComputablePred.not hP⟩
  | succ n ih =>
    obtain ⟨ihS, ihP⟩ := ih
    refine ⟨?_, ?_⟩
    · intro P hP
      obtain ⟨Q, hQ, hiff⟩ := hP
      exact ⟨fun z ↦ ¬ Q z, ihP Q hQ, fun x ↦ (not_congr (hiff x)).trans not_exists⟩
    · intro P hP
      obtain ⟨Q, hQ, hiff⟩ := hP
      exact ⟨fun z ↦ ¬ Q z, ihS Q hQ, fun x ↦ (not_congr (hiff x)).trans not_forall⟩

private theorem sigma_not_of_pi {n : ℕ} {P : ℕ → Prop} (h : IsPi n P) :
    IsSigma n (fun x => ¬P x) :=
  (compl_aux n).2 P h

private theorem pi_of_sigma_not {n : ℕ} {P : ℕ → Prop} (h : IsSigma n (fun x => ¬P x)) :
    IsPi n P :=
  pi_congr ((compl_aux n).1 _ h) fun _ => not_not

private theorem computable_reshuffle : Computable fun q : ℕ =>
    Nat.pair (Nat.pair q.unpair.1 q.unpair.2.unpair.1) q.unpair.2.unpair.2 :=
  (Primrec₂.natPair.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))).to_comp

private theorem pi_forall {n : ℕ} {E : ℕ → Prop} (h : IsPi (n + 1) E) :
    IsPi (n + 1) (fun u => ∀ w, E (Nat.pair u w)) := by
  obtain ⟨F, hF, hE⟩ := h
  refine ⟨_, (comp_closure n).1 F hF _ computable_reshuffle, fun u => ?_⟩
  simp only [hE, Nat.unpair_pair]
  constructor
  · intro h y
    exact h _ _
  · intro h w v
    simpa [Nat.unpair_pair] using h (Nat.pair w v)

private theorem sigma_exists {n : ℕ} {R : ℕ → Prop} (h : IsSigma (n + 1) R) :
    IsSigma (n + 1) (fun x => ∃ y, R (Nat.pair x y)) := by
  obtain ⟨F, hF, hR⟩ := h
  refine ⟨_, (comp_closure n).2 F hF _ computable_reshuffle, fun x => ?_⟩
  simp only [hR, Nat.unpair_pair]
  constructor
  · rintro ⟨w, v, h⟩
    exact ⟨Nat.pair w v, by simpa [Nat.unpair_pair] using h⟩
  · rintro ⟨y, h⟩
    exact ⟨_, _, h⟩

/-! ### Post's theorem -/

/-- Enumerability relative to an oracle: `Q` is the projection of a set reducible to `X`. -/
private def REin (X Q : ℕ → Prop) : Prop :=
  ∃ R : ℕ → Prop, charFun R ≤ᵀ charFun X ∧ ∀ x, Q x ↔ ∃ y, R (Nat.pair x y)

private theorem re_of_tr {X P : ℕ → Prop} (h : charFun P ≤ᵀ charFun X) : REin X P :=
  ⟨fun z => P z.unpair.1, tr_precomp h computable_unpair_fst, fun x => by simp [Nat.unpair_pair]⟩

private theorem tr_empty_iff {R : ℕ → Prop} :
    charFun R ≤ᵀ charFun (fun _ => False) ↔ ComputablePred R := by
  constructor
  · intro h
    exact ComputablePred.of_turingReducible h
      (ComputablePred.computable_iff.2 ⟨fun _ => false, Computable.const false, by
        funext
        simp⟩)
  · intro h
    exact (computablePred_iff_partrec_charFun.1 h).turingReducible

private theorem sigma_succ_iff (n : ℕ) :
    ∀ Q : ℕ → Prop, IsSigma (n + 1) Q ↔ REin (Jump^[n] (fun _ ↦ False)) Q := by
  induction n with
  | zero =>
    intro Q
    rw [Function.iterate_zero, id]
    constructor
    · rintro ⟨R, hR, hQ⟩
      exact ⟨R, tr_empty_iff.2 hR, hQ⟩
    · rintro ⟨R, hR, hQ⟩
      exact ⟨R, tr_empty_iff.1 hR, hQ⟩
  | succ n ih =>
    intro Q
    rw [Function.iterate_succ_apply']
    constructor
    · rintro ⟨R, hR, hQ⟩
      obtain ⟨R', hR', hR'iff⟩ := (ih _).1 (sigma_not_of_pi hR)
      exact ⟨R, tr_of_not (jump_upper hR' hR'iff), hQ⟩
    · rintro ⟨R, hR, hQ⟩
      obtain ⟨E, hE, hRE⟩ := below_jump hR
      have hEpi : IsPi (n + 1) E := pi_of_sigma_not ((ih _).2 (re_of_tr (tr_not hE)))
      have hRsig : IsSigma (n + 1 + 1) R := ⟨_, pi_forall hEpi, hRE⟩
      exact sigma_congr (sigma_exists hRsig) fun x => (hQ x).symm

/-- **Post's jump characterisation of the arithmetical hierarchy,
`Δ` form**: a set is in `Δₙ₊₁` iff it is Turing reducible to the `n`-th
iterate of the jump of the empty set. (The `Σ` form is relative
enumerability: `Σₙ₊₁` is RE relative to the `n`-th jump, not Turing
reducibility. At `n = 0` the `Σ` form would claim every RE set is
computable, contradicted by the halting set; Turing reducibility
characterizes `Δ`, the RE ∩ co-RE level.) Source: Soare, *Recursively
Enumerable Sets and Degrees*, Ch. I, Theorem 4.5 (Post's theorem); Rogers,
*Theory of Recursive Functions and Effective Computability*, §13.4. -/
public theorem post_jump :
  ∀ {n : ℕ} {P : ℕ → Prop},
    Cslib.Decidability.IsDelta (n + 1) P ↔
      Cslib.Decidability.TuringReduciblePred P
        ((Cslib.Decidability.Jump)^[n] (fun _ ↦ False))
    := by
  intro n P
  constructor
  · rintro ⟨hS, hP⟩
    obtain ⟨A, hA, hPA⟩ := (sigma_succ_iff n P).1 hS
    obtain ⟨B, hB, hPB⟩ := (sigma_succ_iff n _).1 (sigma_not_of_pi hP)
    exact tr_of_re_re hA hB hPA hPB
  · intro h
    exact ⟨(sigma_succ_iff n P).2 (re_of_tr h),
      pi_of_sigma_not ((sigma_succ_iff n _).2 (re_of_tr (tr_not h)))⟩

end Cslib.PostJumpCharacterisationWanted
