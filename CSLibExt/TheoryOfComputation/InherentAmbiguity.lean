/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.InherentAmbiguity
import CSLibExt.Computability.Languages.ContextFree.Reduced
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Inherent ambiguity of the language with two adjacent equal counts

`Cslib.InherentAmbiguityWanted.inherently_ambiguous_example` proves that every grammar for
`{a ^ i b ^ j c ^ k | i = j or j = k}` has two distinct leftmost derivations of some word.

Marking only `a` in a derivation of `a^n b^n c^(n+D)` yields a loop that adds equal numbers
of `a` and `b`. Marking only `c` in a derivation of `a^(n+D) b^n c^n` yields a loop that
adds equal numbers of `b` and `c`. A common multiple `D` lets both derivations reach the
same diagonal word. Their rule lists differ because a derivation supporting both loops would
generate a word whose middle count exceeds both other counts.
-/

set_option autoImplicit false

namespace Cslib.InherentAmbiguityWanted

open Cslib.Language
open scoped List

private abbrev Grammar := ContextFreeGrammar (Fin 3)
private abbrev Word := List (Fin 3)
private abbrev Form (g : Grammar) := List (Symbol (Fin 3) g.NT)
private abbrev Rules (g : Grammar) := List (ContextFreeRule (Fin 3) g.NT)

variable {g : ContextFreeGrammar (Fin 3)}

/-- A yield with its rules listed in leftmost order. -/
private inductive Trace (g : Grammar) : Form g → Word → Rules g → Prop
  | nil : Trace g [] [] []
  | terminal (a : Fin 3) {u : Form g} {w : Word} {rs : Rules g} :
      Trace g u w rs → Trace g (Symbol.terminal a :: u) (a :: w) rs
  | nonterminal {r : ContextFreeRule (Fin 3) g.NT} {u : Form g} {x y : Word} {rs ss : Rules g} :
      r ∈ g.rules → Trace g r.output x rs → Trace g u y ss →
      Trace g (Symbol.nonterminal r.input :: u) (x ++ y) (r :: rs ++ ss)

private theorem trace_of_yields {u : Form g} {w : Word} (h : Yields g u w) :
    ∃ rs, Trace g u w rs := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | terminal a _ ih =>
    obtain ⟨rs, ht⟩ := ih
    exact ⟨rs, .terminal a ht⟩
  | nonterminal hr _ _ ih₁ ih₂ =>
    obtain ⟨rs, ht⟩ := ih₁
    obtain ⟨ss, hs⟩ := ih₂
    exact ⟨_, .nonterminal hr ht hs⟩

private theorem left_prefix {u : Form g} {w : Word} {rs : Rules g}
    (h : LeftDerivation g u w rs) (p : Word) :
    LeftDerivation g (p.map Symbol.terminal ++ u) (p ++ w) rs := by
  induction h with
  | done w => simpa only [List.map_append] using LeftDerivation.done (g := g) (p ++ w)
  | @step q v w r rs hr _ ih =>
    simpa only [List.map_append, List.append_assoc] using
      LeftDerivation.step (p := p ++ q) (v := v) hr
        (by simpa only [List.map_append, List.append_assoc] using ih)

private theorem left_append {u v : Form g} {w x : Word} {rs ss : Rules g}
    (h : LeftDerivation g u w rs) (hv : LeftDerivation g v x ss) :
    LeftDerivation g (u ++ v) (w ++ x) (rs ++ ss) := by
  induction h with
  | done w => simpa using left_prefix hv w
  | @step p tail w r rs hr _ ih =>
    simpa only [List.append_assoc, List.cons_append] using
      LeftDerivation.step (p := p) (v := tail ++ v) hr
        (by simpa only [List.append_assoc] using ih)

private theorem Trace.leftmost {u : Form g} {w : Word} {rs : Rules g}
    (h : Trace g u w rs) : LeftDerivation g u w rs := by
  induction h with
  | nil => exact LeftDerivation.done []
  | terminal a _ ih => exact left_prefix ih [a]
  | nonterminal hr _ _ ih₁ ih₂ =>
    simpa using LeftDerivation.step (p := []) hr (by simpa using left_append ih₁ ih₂)

private theorem Trace.mem_rules {u : Form g} {w : Word} {rs : Rules g} (h : Trace g u w rs) :
    ∀ r ∈ rs, r ∈ g.rules := by
  induction h with
  | nil => simp
  | terminal _ _ ih => exact ih
  | nonterminal hr _ _ ih₁ ih₂ =>
    intro r hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hr
    · rcases List.mem_append.mp hmem with hmem | hmem
      · exact ih₁ _ hmem
      · exact ih₂ _ hmem

/-- The terminal output and rule list on either side of a single nonterminal subtree. -/
private structure Frame (g : Grammar) where
  left : Word
  right : Word
  before : Rules g
  after : Rules g

private def Frame.word (f : Frame g) (w : Word) : Word := f.left ++ w ++ f.right

private def Frame.rules (f : Frame g) (rs : Rules g) : Rules g := f.before ++ rs ++ f.after

private def Frame.Valid (f : Frame g) (A : g.NT) (u : Form g) : Prop :=
  ∀ {x : Word} {ss : Rules g}, Trace g [Symbol.nonterminal A] x ss →
    Trace g u (f.word x) (f.rules ss)

private def Frame.compose (f e : Frame g) : Frame g :=
  ⟨f.left ++ e.left, e.right ++ f.right, f.before ++ e.before, e.after ++ f.after⟩

private theorem Frame.Valid.compose {f e : Frame g} {A B : g.NT} {u : Form g}
    (hf : f.Valid A u) (he : e.Valid B [Symbol.nonterminal A]) :
    (f.compose e).Valid B u := by
  intro x ss hx
  simpa only [Frame.compose, Frame.word, Frame.rules, List.append_assoc] using hf (he hx)

private theorem Frame.word_count (f : Frame g) (w : Word) (a : Fin 3) :
    (f.word w).count a = w.count a + (f.left.count a + f.right.count a) := by
  simp only [Frame.word, List.count_append]
  omega

private theorem Frame.rules_sublist (f : Frame g) {rs ss : Rules g} (h : rs <+ ss) :
    f.rules rs <+ f.rules ss :=
  (h.append_left f.before).append_right f.after

private def Occurs (A : g.NT) (x : Word) (ss : Rules g)
    (u : Form g) (w : Word) (rs : Rules g) : Prop :=
  ∃ f : Frame g, f.Valid A u ∧ w = f.word x ∧ rs = f.rules ss

private theorem Occurs.terminal {A : g.NT} {u : Form g} {w x : Word} {rs ss : Rules g}
    (h : Occurs A x ss u w rs) (a : Fin 3) :
    Occurs A x ss (Symbol.terminal a :: u) (a :: w) rs := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  refine ⟨⟨a :: f.left, f.right, f.before, f.after⟩, ?_, rfl, rfl⟩
  intro y ts hy
  exact Trace.terminal a (hf hy)

private theorem Occurs.in_body {A : g.NT} {r : ContextFreeRule (Fin 3) g.NT}
    {u : Form g} {w x y : Word} {rs ss ts : Rules g}
    (h : Occurs A x ts r.output w rs) (hr : r ∈ g.rules) (hy : Trace g u y ss) :
    Occurs A x ts (Symbol.nonterminal r.input :: u) (w ++ y) (r :: rs ++ ss) := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  refine ⟨⟨f.left, f.right ++ y, r :: f.before, f.after ++ ss⟩, ?_, ?_, ?_⟩
  · intro z qs hz
    simpa only [Frame.word, Frame.rules, List.cons_append, List.append_assoc] using
      Trace.nonterminal hr (hf hz) hy
  · simp only [Frame.word, List.append_assoc]
  · simp only [Frame.rules, List.cons_append, List.append_assoc]

private theorem Occurs.in_tail {A : g.NT} {r : ContextFreeRule (Fin 3) g.NT}
    {u : Form g} {w x y : Word} {rs ss ts : Rules g}
    (h : Occurs A x ts u y ss) (hr : r ∈ g.rules) (hw : Trace g r.output w rs) :
    Occurs A x ts (Symbol.nonterminal r.input :: u) (w ++ y) (r :: rs ++ ss) := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  refine ⟨⟨w ++ f.left, f.right, r :: rs ++ f.before, f.after⟩, ?_, ?_, ?_⟩
  · intro z qs hz
    simpa only [Frame.word, Frame.rules, List.cons_append, List.append_assoc] using
      Trace.nonterminal hr hw (hf hz)
  · simp only [Frame.word, List.append_assoc]
  · simp only [Frame.rules, List.cons_append, List.append_assoc]

private theorem occurs_head {r : ContextFreeRule (Fin 3) g.NT} {u : Form g}
    {x y : Word} {rs ss : Rules g} (hy : Trace g u y ss) :
    Occurs r.input x (r :: rs) (Symbol.nonterminal r.input :: u)
      (x ++ y) (r :: rs ++ ss) := by
  refine ⟨⟨[], y, [], ss⟩, ?_, rfl, rfl⟩
  intro z ts hz
  generalize r.input = A at hz ⊢
  cases hz with
  | nonterminal hr hbody hnil =>
    cases hnil
    simpa [Frame.word, Frame.rules] using Trace.nonterminal hr hbody hy

private theorem Trace.locate {u : Form g} {w : Word} {rs : Rules g}
    (h : Trace g u w rs) {r : ContextFreeRule (Fin 3) g.NT} (hr : r ∈ rs) :
    ∃ x ss, Trace g [Symbol.nonterminal r.input] x ss ∧ Occurs r.input x ss u w rs := by
  induction h with
  | nil => simp at hr
  | terminal a _ ih =>
    obtain ⟨x, ss, hx, ho⟩ := ih hr
    exact ⟨x, ss, hx, ho.terminal a⟩
  | nonterminal hrule hbody htail ih₁ ih₂ =>
    rcases List.mem_cons.mp hr with rfl | hm
    · exact ⟨_, _, by simpa using Trace.nonterminal hrule hbody Trace.nil, occurs_head htail⟩
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨x, ss, hx, ho⟩ := ih₁ hm
        exact ⟨x, ss, hx, ho.in_body hrule htail⟩
      · obtain ⟨x, ss, hx, ho⟩ := ih₂ hm
        exact ⟨x, ss, hx, ho.in_tail hrule hbody⟩

private theorem Occurs.sublist {A : g.NT} {u : Form g} {w x : Word} {rs ss : Rules g}
    (h : Occurs A x ss u w rs) : ss <+ rs := by
  obtain ⟨f, _, _, rfl⟩ := h
  exact (List.sublist_append_right f.before ss).trans (List.sublist_append_left _ f.after)

/-- In a forest with more than `u.length * n` marks, some root has more than `n` marks. -/
private theorem Trace.pick {u : Form g} {w : Word} {rs : Rules g} (h : Trace g u w rs)
    {a : Fin 3} {n : ℕ} (hn : 0 < n) (hw : u.length * n < w.count a) :
    ∃ A x ss, n < x.count a ∧ Trace g [Symbol.nonterminal A] x ss ∧ Occurs A x ss u w rs := by
  induction h with
  | nil => simp at hw
  | terminal b _ ih =>
    have hh := List.count_cons (a := a) (b := b) (l := ‹Word›)
    obtain ⟨A, x, ss, hx, ht, ho⟩ := ih (by
      rw [List.length_cons, Nat.succ_mul, hh] at hw
      split at hw <;> omega)
    exact ⟨A, x, ss, hx, ht, ho.terminal b⟩
  | @nonterminal r u x y rs ss hr hbody htail _ ih =>
    by_cases hx : n < x.count a
    · exact ⟨r.input, x, r :: rs, hx, by simpa using Trace.nonterminal hr hbody Trace.nil,
        occurs_head htail⟩
    · obtain ⟨A, z, ts, hz, ht, ho⟩ := ih (by
        rw [List.length_cons, Nat.succ_mul, List.count_append] at hw
        omega)
      exact ⟨A, z, ts, hz, ht, ho.in_tail hr hbody⟩

/-- The mark bound for a singleton tree with no usable positive loop of the indicated size.
A descent that loses marks removes the current root label from the available labels. -/
private theorem Trace.count_le_pow {R B : ℕ} (hR : 0 < R)
    (hwidth : ∀ r ∈ g.rules, (r : ContextFreeRule (Fin 3) g.NT).output.length ≤ R)
    {a : Fin 3} {A : g.NT} {w : Word} {rs : Rules g}
    (h : Trace g [Symbol.nonterminal A] w rs) (hw : w.count a ≤ B)
    (S : Finset g.NT) (hS : ∀ r ∈ rs, ContextFreeRule.input r ∈ S)
    (hloop : ∀ r ∈ rs, ∀ f : Frame g, f.Valid r.input [Symbol.nonterminal r.input] →
      0 < f.left.count a + f.right.count a → B < f.left.count a + f.right.count a) :
    w.count a ≤ R ^ S.card := by
  classical
  induction hn : rs.length using Nat.strong_induction_on generalizing A w rs S with
  | ind n ih =>
    by_contra! hlarge
    cases h with
    | @nonterminal r _ x y ps qs hr hb ht =>
      cases ht
      simp only [List.append_nil] at *
      have hmem : r.input ∈ S := hS r (by simp)
      have hcard : S.card = (S.erase r.input).card + 1 := by
        rw [Finset.card_erase_of_mem hmem]
        have := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      let m := R ^ (S.erase r.input).card
      have hm : 0 < m := Nat.pow_pos hR
      have hbig : r.output.length * m < x.count a := by
        rw [hcard, Nat.pow_succ, Nat.mul_comm] at hlarge
        exact (Nat.mul_le_mul_right m (hwidth r hr)).trans_lt hlarge
      obtain ⟨C, z, ts, hz, htz, ho⟩ := hb.pick hm hbig
      have hsub := ho.sublist
      have hlt : ts.length < n := by
        have := hsub.length_le
        simp only [List.length_cons] at hn
        omega
      have hin : ∀ t ∈ ts, t ∈ r :: ps := fun t ht =>
        List.mem_cons_of_mem _ (hsub.subset ht)
      obtain ⟨f, hf, he, _⟩ := ho
      have hcount : x.count a = z.count a + (f.left.count a + f.right.count a) := by
        rw [he, Frame.word_count]
      have hbound : z.count a ≤ B := by omega
      have hloop' := fun t ht => hloop t (hin t ht)
      by_cases heq : z.count a = x.count a
      · have := ih _ hlt htz hbound S (fun t ht => hS t (hin t ht)) hloop' rfl
        omega
      · have herase : ∀ t ∈ ts, ContextFreeRule.input t ∈ S.erase r.input := by
          intro t ht
          refine Finset.mem_erase.mpr ⟨?_, hS t (hin t ht)⟩
          intro htr
          obtain ⟨zz, us, hzz, ho'⟩ := htz.locate ht
          obtain ⟨e, he', hze, _⟩ := ho'
          have hce : e.Valid r.input [Symbol.nonterminal C] := htr ▸ he'
          let d := { f.compose e with before := r :: (f.compose e).before }
          have hd : d.Valid r.input [Symbol.nonterminal r.input] := by
            intro v vs hv
            simpa [d, Frame.compose, Frame.word, Frame.rules, List.append_assoc] using
              (Trace.nonterminal hr (hf (hce hv)) Trace.nil)
          have hdz : x.count a = zz.count a + (d.left.count a + d.right.count a) := by
            rw [hcount, hze, Frame.word_count]
            simp only [d, Frame.compose, List.count_append]
            omega
          have hpos : 0 < d.left.count a + d.right.count a := by
            simp only [d, Frame.compose, List.count_append]
            omega
          have := hloop r (by simp) d hd hpos
          omega
        have := ih _ hlt htz hbound (S.erase r.input) herase hloop' rfl
        exact (Nat.not_le_of_lt hz) this

/-- Descend to a subtree with a mark count within one production's branching factor of
the threshold. This bounds the increment of a loop found in that subtree. -/
private theorem Trace.bounded_subtree {R n : ℕ} (hn : 0 < n)
    (hwidth : ∀ r ∈ g.rules, (r : ContextFreeRule (Fin 3) g.NT).output.length ≤ R)
    {A : g.NT} {w : Word} {rs : Rules g} (h : Trace g [Symbol.nonterminal A] w rs)
    {a : Fin 3} (hw : n < w.count a) :
    ∃ C z ts, n < z.count a ∧ z.count a ≤ R * n ∧
      Trace g [Symbol.nonterminal C] z ts ∧ ts <+ rs := by
  induction hs : rs.length using Nat.strong_induction_on generalizing A w rs with
  | ind k ih =>
    by_cases hw' : w.count a ≤ R * n
    · exact ⟨A, w, rs, hw, hw', h, List.Sublist.refl _⟩
    · cases h with
      | @nonterminal r _ x y ps qs hr hb ht =>
        cases ht
        simp only [List.append_nil] at *
        obtain ⟨C, z, ts, hz, htz, ho⟩ := hb.pick (a := a) hn
          ((Nat.mul_le_mul_right n (hwidth r hr)).trans_lt (Nat.lt_of_not_ge hw'))
        have hsub := ho.sublist
        have hlt : ts.length < k := by
          have := hsub.length_le
          simp only [List.length_cons] at hs
          omega
        obtain ⟨D, v, us, hv, hv', hu, hus⟩ := ih _ hlt htz hz rfl
        exact ⟨D, v, us, hv, hv', hu, hus.trans (hsub.trans (List.sublist_cons_self _ _))⟩

private theorem Trace.exists_loop {R : ℕ} (hR : 0 < R)
    (hwidth : ∀ r ∈ g.rules, (r : ContextFreeRule (Fin 3) g.NT).output.length ≤ R)
    {A : g.NT} {w : Word} {rs : Rules g} (h : Trace g [Symbol.nonterminal A] w rs)
    {a : Fin 3} (hw : R ^ (grammarNTs g).card < w.count a) :
    ∃ r ∈ rs, ∃ f : Frame g, f.Valid r.input [Symbol.nonterminal r.input] ∧
      0 < f.left.count a + f.right.count a ∧
      f.left.count a + f.right.count a ≤ R * R ^ (grammarNTs g).card := by
  classical
  obtain ⟨C, z, ts, hz, hz', ht, hsub⟩ := h.bounded_subtree (Nat.pow_pos hR) hwidth hw
  by_contra! hnone
  exact (Nat.not_le_of_lt hz) (ht.count_le_pow hR hwidth hz' (grammarNTs g)
    (fun r hr => mem_grammarNTs_of_rule_input (ht.mem_rules r hr))
    (fun r hr f hf hp => hnone r (hsub.subset hr) f hf hp))

private def Frame.increment (f : Frame g) (a : Fin 3) : ℕ :=
  f.left.count a + f.right.count a

private theorem Trace.pump {u : Form g} {w : Word} {rs : Rules g} (h : Trace g u w rs)
    {r : ContextFreeRule (Fin 3) g.NT} (hr : r ∈ rs) {f : Frame g}
    (hf : f.Valid r.input [Symbol.nonterminal r.input]) (k : ℕ) :
    ∃ w' rs', Trace g u w' rs' ∧ rs <+ rs' ∧
      ∀ a, w'.count a = w.count a + k * f.increment a := by
  induction k with
  | zero => exact ⟨w, rs, h, List.Sublist.refl _, by simp⟩
  | succ k ih =>
    obtain ⟨v, ss, hv, hsub, hc⟩ := ih
    obtain ⟨x, ts, hx, ho⟩ := hv.locate (hsub.subset hr)
    obtain ⟨e, he, rfl, rfl⟩ := ho
    refine ⟨_, _, he (hf hx), hsub.trans (e.rules_sublist ?_), ?_⟩
    · exact (List.sublist_append_right f.before ts).trans (List.sublist_append_left _ f.after)
    · intro a
      have hcount := hc a
      rw [e.word_count] at hcount
      rw [e.word_count, f.word_count, Nat.succ_mul]
      simp only [Frame.increment] at hcount ⊢
      omega

private def blocks (i j k : ℕ) : Word :=
  List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2

private theorem blocks_counts (i j k : ℕ) :
    (blocks i j k).count 0 = i ∧ (blocks i j k).count 1 = j ∧ (blocks i j k).count 2 = k := by
  simp [blocks, List.count_append, List.count_replicate]

private theorem counts_of_mem {w : Word} (hw : w ∈ inherentlyAmbiguousLang) :
    w.count 0 = w.count 1 ∨ w.count 1 = w.count 2 := by
  obtain ⟨i, j, k, hij | hjk, rfl⟩ := hw
  · obtain ⟨h₀, h₁, _⟩ := blocks_counts i j k
    exact Or.inl (h₀.trans (hij.trans h₁.symm))
  · obtain ⟨_, h₁, h₂⟩ := blocks_counts i j k
    exact Or.inr (h₁.trans (hjk.trans h₂.symm))

private theorem eq_blocks_of_mem {w : Word} (hw : w ∈ inherentlyAmbiguousLang) :
    w = blocks (w.count 0) (w.count 1) (w.count 2) := by
  obtain ⟨i, j, k, _, rfl⟩ := hw
  change blocks i j k = blocks ((blocks i j k).count 0)
    ((blocks i j k).count 1) ((blocks i j k).count 2)
  obtain ⟨h₀, h₁, h₂⟩ := blocks_counts i j k
  rw [h₀, h₁, h₂]

private theorem sorted_of_mem {w : Word} (hw : w ∈ inherentlyAmbiguousLang) :
    w.Pairwise (· ≤ ·) := by
  rw [eq_blocks_of_mem hw]
  simp (config := { decide := true }) [blocks, List.pairwise_append, List.pairwise_replicate,
    List.mem_replicate]

private theorem letter_cases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

private theorem monochromatic {l : Word} (hl : (l ++ l).Pairwise (· ≤ ·)) :
    ∃ a : Fin 3, ∀ b ∈ l, b = a := by
  cases l with
  | nil => exact ⟨0, by simp⟩
  | cons a l =>
    refine ⟨a, fun b hb => ?_⟩
    have hle := (List.pairwise_append.mp hl).2.2
    exact le_antisymm (hle b hb a (by simp)) (hle a (by simp) b hb)

private theorem Trace.loop_missing_letter (hg : g.language = inherentlyAmbiguousLang)
    {w : Word} {rs : Rules g} (h : Trace g [Symbol.nonterminal g.initial] w rs)
    {r : ContextFreeRule (Fin 3) g.NT} (hr : r ∈ rs) {f : Frame g}
    (hf : f.Valid r.input [Symbol.nonterminal r.input]) :
    f.increment 0 = 0 ∨ f.increment 1 = 0 ∨ f.increment 2 = 0 := by
  obtain ⟨x, ts, hx, ho⟩ := h.locate hr
  obtain ⟨e, he, _, _⟩ := ho
  have ht := he ((hf.compose hf) hx)
  have hs := sorted_of_mem (hg ▸ ht.leftmost.mem_language)
  have hm : ((f.compose f).word x).Pairwise (· ≤ ·) :=
    (List.pairwise_append.mp (List.pairwise_append.mp hs).1).2.1
  have hl : (f.left ++ f.left).Pairwise (· ≤ ·) :=
    (List.pairwise_append.mp (List.pairwise_append.mp hm).1).1
  have hr' : (f.right ++ f.right).Pairwise (· ≤ ·) := (List.pairwise_append.mp hm).2.1
  obtain ⟨a, ha⟩ := monochromatic hl
  obtain ⟨b, hb⟩ := monochromatic hr'
  have hthird : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨c, hca, hcb⟩ := hthird a b
  have hzero : f.increment c = 0 := by
    have h₁ : c ∉ f.left := fun hmem => hca (ha c hmem)
    have h₂ : c ∉ f.right := fun hmem => hcb (hb c hmem)
    simp [Frame.increment, List.count_eq_zero.mpr h₁, List.count_eq_zero.mpr h₂]
  rcases letter_cases c with rfl | rfl | rfl
  · exact Or.inl hzero
  · exact Or.inr (Or.inl hzero)
  · exact Or.inr (Or.inr hzero)

private theorem Trace.pumped_counts (hg : g.language = inherentlyAmbiguousLang)
    {w : Word} {rs : Rules g} (h : Trace g [Symbol.nonterminal g.initial] w rs)
    {r : ContextFreeRule (Fin 3) g.NT} (hr : r ∈ rs) {f : Frame g}
    (hf : f.Valid r.input [Symbol.nonterminal r.input]) (k : ℕ) :
    w.count 0 + k * f.increment 0 = w.count 1 + k * f.increment 1 ∨
    w.count 1 + k * f.increment 1 = w.count 2 + k * f.increment 2 := by
  obtain ⟨v, ss, hs, _, hc⟩ := h.pump hr hf k
  have he := counts_of_mem (hg ▸ hs.leftmost.mem_language)
  rwa [hc 0, hc 1, hc 2] at he

private theorem Trace.loop_ab (hg : g.language = inherentlyAmbiguousLang) {n D : ℕ}
    (hD : 0 < D) {rs : Rules g}
    (h : Trace g [Symbol.nonterminal g.initial] (blocks n n (n + D)) rs)
    {r : ContextFreeRule (Fin 3) g.NT} (hr : r ∈ rs) {f : Frame g}
    (hf : f.Valid r.input [Symbol.nonterminal r.input]) (hp : 0 < f.increment 0) :
    f.increment 1 = f.increment 0 ∧ f.increment 2 = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := blocks_counts n n (n + D)
  have hOne := h.pumped_counts hg hr hf 1
  have hTwo := h.pumped_counts hg hr hf 2
  rw [h₀, h₁, h₂, one_mul, one_mul, one_mul] at hOne
  rw [h₀, h₁, h₂] at hTwo
  have heq : f.increment 1 = f.increment 0 := by omega
  have hz := h.loop_missing_letter hg hr hf
  exact ⟨heq, by omega⟩

private theorem Trace.loop_bc (hg : g.language = inherentlyAmbiguousLang) {n D : ℕ}
    (hD : 0 < D) {rs : Rules g}
    (h : Trace g [Symbol.nonterminal g.initial] (blocks (n + D) n n) rs)
    {r : ContextFreeRule (Fin 3) g.NT} (hr : r ∈ rs) {f : Frame g}
    (hf : f.Valid r.input [Symbol.nonterminal r.input]) (hp : 0 < f.increment 2) :
    f.increment 1 = f.increment 2 ∧ f.increment 0 = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := blocks_counts (n + D) n n
  have hOne := h.pumped_counts hg hr hf 1
  have hTwo := h.pumped_counts hg hr hf 2
  rw [h₀, h₁, h₂, one_mul, one_mul, one_mul] at hOne
  rw [h₀, h₁, h₂] at hTwo
  have heq : f.increment 1 = f.increment 2 := by omega
  have hz := h.loop_missing_letter hg hr hf
  exact ⟨heq, by omega⟩

private theorem trace_of_language (hg : g.language = inherentlyAmbiguousLang)
    {i j k : ℕ} (h : i = j ∨ j = k) :
    ∃ rs, Trace g [Symbol.nonterminal g.initial] (blocks i j k) rs := by
  apply trace_of_yields (mem_language_iff_yields.mp _)
  rw [hg]
  exact ⟨i, j, k, h, rfl⟩

private theorem Trace.on_diagonal (hg : g.language = inherentlyAmbiguousLang)
    {w : Word} {rs : Rules g} (h : Trace g [Symbol.nonterminal g.initial] w rs)
    {r : ContextFreeRule (Fin 3) g.NT} (hr : r ∈ rs) {f : Frame g}
    (hf : f.Valid r.input [Symbol.nonterminal r.input]) {k a : ℕ}
    (hc : ∀ x : Fin 3, w.count x + k * f.increment x = a) :
    ∃ ss, Trace g [Symbol.nonterminal g.initial] (blocks a a a) ss ∧ r ∈ ss := by
  obtain ⟨v, ss, hv, hsub, hcounts⟩ := h.pump hr hf k
  have he := eq_blocks_of_mem (hg ▸ hv.leftmost.mem_language)
  have hcount (x : Fin 3) : v.count x = a := (hcounts x).trans (hc x)
  rw [hcount 0, hcount 1, hcount 2] at he
  exact ⟨ss, he ▸ hv, hsub.subset hr⟩

@[expose] public section

/-- **Inherent ambiguity of `{a ^ i b ^ j c ^ k | i = j or j = k}`**: every context-free
grammar generating `Cslib.Language.inherentlyAmbiguousLang` is ambiguous, in the sense
of `Cslib.Language.IsAmbiguous` (some word has two different leftmost derivations).
The context-free half is proved in CSLibExt as
`Cslib.Language.inherentlyAmbiguousLang_isContextFree`; what remains is the
derivation-tree pumping argument (a grammar for the language must give two different
parse trees to some word `a ^ n b ^ n c ^ n`).
Source: S. Ginsburg, The Mathematical Theory of Context-Free Languages, McGraw-Hill, 1966;
J. E. Hopcroft and J. D. Ullman, Introduction to Automata Theory, Languages, and
Computation, Addison-Wesley, 1979, Chapter 7. -/
public theorem inherently_ambiguous_example :
  ∀ g : ContextFreeGrammar (Fin 3), g.language =
    Cslib.Language.inherentlyAmbiguousLang → Cslib.Language.IsAmbiguous g := by
  classical
  intro g hg
  let R := max 1 (g.rules.sup fun r => r.output.length)
  have hR : 0 < R := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hwidth (r : ContextFreeRule (Fin 3) g.NT) (hr : r ∈ g.rules) :
      r.output.length ≤ R := (Finset.le_sup (f := fun r => r.output.length) hr).trans
        (le_max_right _ _)
  let M := R ^ (grammarNTs g).card
  let n := M + 1
  let D := (R * M).factorial
  have hD : 0 < D := Nat.factorial_pos _
  obtain ⟨rs, hab⟩ := trace_of_language hg (i := n) (j := n) (k := n + D) (Or.inl rfl)
  obtain ⟨ss, hbc⟩ := trace_of_language hg (i := n + D) (j := n) (k := n) (Or.inr rfl)
  obtain ⟨r, hr, f, hf, (hfp : 0 < f.increment 0), (hfb : f.increment 0 ≤ R * M)⟩ :=
    hab.exists_loop hR hwidth (a := 0)
      (by rw [(blocks_counts n n (n + D)).1]; exact Nat.lt_succ_self _)
  obtain ⟨s, hs, e, he, (hep : 0 < e.increment 2), (heb : e.increment 2 ≤ R * M)⟩ :=
    hbc.exists_loop hR hwidth (a := 2)
      (by rw [(blocks_counts (n + D) n n).2.2]; exact Nat.lt_succ_self _)
  obtain ⟨hf₁, hf₂⟩ := hab.loop_ab hg hD hr hf hfp
  obtain ⟨he₁, he₀⟩ := hbc.loop_bc hg hD hs he hep
  have hfd : f.increment 0 ∣ D := Nat.dvd_factorial hfp hfb
  have hed : e.increment 2 ∣ D := Nat.dvd_factorial hep heb
  obtain ⟨rs', ht₁, hr'⟩ := hab.on_diagonal hg hr hf (k := D / f.increment 0) (a := n + D) (by
    intro x
    obtain ⟨h₀, h₁, h₂⟩ := blocks_counts n n (n + D)
    rcases letter_cases x with rfl | rfl | rfl
    · rw [h₀, Nat.div_mul_cancel hfd]
    · rw [h₁, hf₁, Nat.div_mul_cancel hfd]
    · rw [h₂, hf₂, Nat.mul_zero, Nat.add_zero])
  obtain ⟨ss', ht₂, hs'⟩ := hbc.on_diagonal hg hs he (k := D / e.increment 2) (a := n + D) (by
    intro x
    obtain ⟨h₀, h₁, h₂⟩ := blocks_counts (n + D) n n
    rcases letter_cases x with rfl | rfl | rfl
    · rw [h₀, he₀, Nat.mul_zero, Nat.add_zero]
    · rw [h₁, he₁, Nat.div_mul_cancel hed]
    · rw [h₂, Nat.div_mul_cancel hed])
  refine ⟨blocks (n + D) (n + D) (n + D), rs', ss', ?_, ht₁.leftmost, ht₂.leftmost⟩
  intro hrs
  have hs'' : s ∈ rs' := hrs ▸ hs'
  obtain ⟨v, ts, hv, hsub, hc⟩ := ht₁.pump hr' hf 1
  obtain ⟨z, us, hz, _, hd⟩ := hv.pump (hsub.subset hs'') he 1
  have hcounts := counts_of_mem (hg ▸ hz.leftmost.mem_language)
  obtain ⟨h₀, h₁, h₂⟩ := blocks_counts (n + D) (n + D) (n + D)
  rw [hd 0, hd 1, hd 2, hc 0, hc 1, hc 2, h₀, h₁, h₂] at hcounts
  simp only [one_mul, hf₁, hf₂, he₀, he₁, Nat.add_zero] at hcounts
  omega

end

end Cslib.InherentAmbiguityWanted
