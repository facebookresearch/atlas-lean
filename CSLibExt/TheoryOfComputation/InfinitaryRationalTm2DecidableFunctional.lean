/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Transducers.InfinitaryRational
public import CSLibExt.Computability.Decidability.Basic
import CSLibExt.Computability.Decidability.PrimrecList

/-!
# Deciding functionality of Büchi transducers

We prove Gire's functionality theorem, `Cslib.Automata.BuchiTransducer.tm2Decidable_functional`.
An interleaved product stores the unmatched suffix of the common input. A disagreement
has a finite prefix reaching two different letters at the same output position, followed
by a cycle witnessing acceptance and progress on both tapes. A signed counter tracks the
position difference up to the two selected letters. The finite saturation for walks of
total weight zero gives a primitive recursive test.
-/

@[expose] public section

namespace Cslib.Automata.BuchiTransducer

open ωSequence Filter

-- The expanded counter graph uses nested tuple encodings for vertices and arcs.
set_option synthInstance.maxSize 1024

private abbrev Table := BuchiTransducer ℕ ℕ
private abbrev Label := List ℕ × List ℕ
private abbrev Edge := ℕ × Label × ℕ
private abbrev Move := Bool × Edge

-- Each side of a configuration stores its state and its unmatched input suffix.
private abbrev Cfg := (ℕ × List ℕ) × (ℕ × List ℕ)

private def start (t : Table) : Cfg := ((t.initial, []), (t.initial, []))

private def names (t : Table) : List ℕ :=
  t.initial :: (t.finalStates ++ t.edges.map Prod.fst ++ t.edges.map (fun e => e.2.2))

private def suffixes (t : Table) : List (List ℕ) :=
  [] :: t.edges.flatMap fun e => (List.range (e.2.1.1.length + 1)).map
    fun i => e.2.1.1.drop i

private def pairs {α β : Type*} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

@[simp] private theorem mem_pairs {α β : Type*} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x, y) ∈ pairs xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [pairs, List.mem_flatMap, List.mem_map, and_left_comm]

private def cfgs (t : Table) : List Cfg :=
  let side := pairs (names t) (suffixes t)
  pairs side side

private theorem mem_cfgs {t : Table} {s : Cfg} :
    s ∈ cfgs t ↔
      s.1.1 ∈ names t ∧ s.1.2 ∈ suffixes t ∧
      s.2.1 ∈ names t ∧ s.2.2 ∈ suffixes t := by
  rcases s with ⟨⟨p, r⟩, q, s⟩
  simp [cfgs, and_assoc]

private theorem drop_mem_suffixes {t : Table} {w : List ℕ} (hw : w ∈ suffixes t) (n : ℕ) :
    w.drop n ∈ suffixes t := by
  simp only [suffixes, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range] at hw ⊢
  rcases hw with rfl | ⟨e, he, i, _, rfl⟩
  · exact Or.inl List.drop_nil
  rw [List.drop_drop]
  by_cases h : i + n < e.2.1.1.length + 1
  · exact Or.inr ⟨e, he, i + n, h, rfl⟩
  · exact Or.inl (List.drop_eq_nil_of_le (by omega))

private theorem input_mem_suffixes {t : Table} {e : Edge} (he : e ∈ t.edges) :
    e.2.1.1 ∈ suffixes t := by
  simp only [suffixes, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inr ⟨e, he, 0, Nat.zero_lt_succ _, List.drop_zero⟩

private def edgesOnSide (left : Bool) (m : Move) : List Edge :=
  if m.1 = left then [m.2] else []

private def trace (left : Bool) (ms : List Move) : List Edge :=
  ms.flatMap (edgesOnSide left)

private def onSide (left : Bool) (m : Move) : List Label :=
  (edgesOnSide left m).map fun e => e.2.1

private def tape (left : Bool) (ms : List Move) : List Label :=
  (trace left ms).map fun e => e.2.1

private def input (ls : List Label) : List ℕ := (ls.map Prod.fst).flatten

private def output (ls : List Label) : List ℕ := (ls.map Prod.snd).flatten

@[simp] private theorem tape_append (left : Bool) (ms ns : List Move) :
    tape left (ms ++ ns) = tape left ms ++ tape left ns := by simp [tape, trace]

@[simp] private theorem input_append (ls rs : List Label) :
    input (ls ++ rs) = input ls ++ input rs := by simp [input]

@[simp] private theorem output_append (ls rs : List Label) :
    output (ls ++ rs) = output ls ++ output rs := by simp [output]

private def joined (s : Cfg) (u v : List ℕ) : Prop :=
  u ++ s.2.2 = v ++ s.1.2

private def step (t : Table) (s : Cfg) (m : Move) (s' : Cfg) : Prop :=
  m.2 ∈ t.edges ∧ s' ∈ cfgs t ∧ (s.1.2 = [] ∨ s.2.2 = []) ∧
    (if m.1 then m.2.1 = s.1.1 ∧ s'.1.1 = m.2.2.2 ∧ s'.2.1 = s.2.1
      else m.2.1 = s.2.1 ∧ s'.2.1 = m.2.2.2 ∧ s'.1.1 = s.1.1) ∧
    joined s' (s.1.2 ++ input (onSide true m)) (s.2.2 ++ input (onSide false m))

private def productGraph (t : Table) : LTS Cfg Move := ⟨step t⟩

private def originalGraph (t : Table) : LTS ℕ Edge :=
  ⟨fun p e q => e ∈ t.edges ∧ e.1 = p ∧ e.2.2 = q⟩

private theorem step_joined {t : Table} {s s' : Cfg} {m : Move} {u v : List ℕ}
    (h : step t s m s') (huv : joined s u v) :
    joined s' (u ++ input (onSide true m)) (v ++ input (onSide false m)) := by
  obtain ⟨_, _, hc, _, he⟩ := h
  rcases hc with hr | hr
  · simp only [joined, hr, List.append_nil, List.nil_append] at huv he
    subst v
    simpa only [joined, List.append_assoc] using congrArg (u ++ ·) he
  · simp only [joined, hr, List.append_nil, List.nil_append] at huv he
    subst u
    simpa only [joined, List.append_assoc] using congrArg (v ++ ·) he

private theorem path_joined {t : Table} {s s' : Cfg} {ms : List Move}
    (h : (productGraph t).MTr s ms s') (u v : List ℕ) (huv : joined s u v) :
    joined s' (u ++ input (tape true ms)) (v ++ input (tape false ms)) := by
  induction h generalizing u v with
  | refl => simpa [tape, trace, input] using huv
  | stepL hstep _ ih =>
    simpa [tape, trace, onSide, List.append_assoc] using ih _ _ (step_joined hstep huv)

private theorem path_tapes {t : Table} {s s' : Cfg} {ms : List Move}
    (h : (productGraph t).MTr s ms s') :
    (originalGraph t).MTr s.1.1 (trace true ms) s'.1.1 ∧
      (originalGraph t).MTr s.2.1 (trace false ms) s'.2.1 := by
  induction h with
  | refl => exact ⟨.refl, .refl⟩
  | @stepL s m u ms v hstep _ ih =>
    rcases m with ⟨side, p, l, q⟩
    obtain ⟨he, _, _, hs, _⟩ := hstep
    cases side
    · change p = s.2.1 ∧ u.2.1 = q ∧ u.1.1 = s.1.1 at hs
      obtain ⟨rfl, hq, hp⟩ := hs
      refine ⟨?_, LTS.MTr.stepL ?_ ih.2⟩
      · simpa [trace, edgesOnSide, hp] using ih.1
      · exact ⟨he, rfl, hq.symm⟩
    · change p = s.1.1 ∧ u.1.1 = q ∧ u.2.1 = s.2.1 at hs
      obtain ⟨rfl, hq, hp⟩ := hs
      refine ⟨LTS.MTr.stepL ?_ ih.1, ?_⟩
      · exact ⟨he, rfl, hq.symm⟩
      · simpa [trace, edgesOnSide, hp] using ih.2

/-! ## Synchronizing accepting runs -/

-- The positions of the two runs after a finite number of interleaved moves.
private def schedule (a b : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let s := schedule a b n
    if a s.1 ≤ b s.2 then (s.1 + 1, s.2) else (s.1, s.2 + 1)

private theorem schedule_sum (a b : ℕ → ℕ) (n : ℕ) :
    (schedule a b n).1 + (schedule a b n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [schedule]
    split <;> omega

private theorem schedule_mono (a b : ℕ → ℕ) :
    Monotone (fun n => (schedule a b n).1) ∧ Monotone (fun n => (schedule a b n).2) := by
  constructor <;> apply monotone_nat_of_le_succ <;> intro n <;>
    rw [schedule] <;> split <;> omega

private theorem schedule_hits {a b : ℕ → ℕ} (ha : Monotone a) (hb : Monotone b)
    (hua : ∀ k, ∃ i, k ≤ a i) (hub : ∀ k, ∃ j, k ≤ b j) :
    (∀ i, ∃ n, (schedule a b n).1 = i) ∧ (∀ j, ∃ n, (schedule a b n).2 = j) := by
  have hleft (i : ℕ) : ∃ n, i ≤ (schedule a b n).1 := by
    by_contra! h
    obtain ⟨j, hj⟩ := hub (a i)
    have htake (n : ℕ) (hn : j + i ≤ n) :
        (schedule a b (n + 1)).1 = (schedule a b n).1 + 1 := by
      rw [schedule, ite_eq_left]
      have hlt := h n
      have hg := schedule_sum a b n
      exact (ha hlt.le).trans (hj.trans (hb (by omega)))
    have hinc (k : ℕ) : k ≤ (schedule a b (j + i + k)).1 := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        rw [← Nat.add_assoc, htake _ (by omega)]
        omega
    exact (h _).not_ge (hinc i)
  have hright (j : ℕ) : ∃ n, j ≤ (schedule a b n).2 := by
    by_contra! h
    obtain ⟨i, hi⟩ := hua (b j + 1)
    have htake (n : ℕ) (hn : i + j ≤ n) :
        (schedule a b (n + 1)).2 = (schedule a b n).2 + 1 := by
      rw [schedule, ite_eq_right]
      have hlt := h n
      have hg := schedule_sum a b n
      have hia : a i ≤ a (schedule a b n).1 := ha (by omega)
      have hjb := hb (h n).le
      omega
    have hinc (k : ℕ) : k ≤ (schedule a b (i + j + k)).2 := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        rw [← Nat.add_assoc, htake _ (by omega)]
        omega
    exact (h _).not_ge (hinc j)
  constructor
  · intro i
    have h := Nat.find_spec (hleft i)
    refine ⟨Nat.find (hleft i), le_antisymm ?_ h⟩
    generalize hn : Nat.find (hleft i) = n at h ⊢
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have hprev := Nat.find_min (hleft i) (show n < Nat.find (hleft i) by omega)
      rw [schedule]
      split <;> omega
  · intro j
    have h := Nat.find_spec (hright j)
    refine ⟨Nat.find (hright j), le_antisymm ?_ h⟩
    generalize hn : Nat.find (hright j) = n at h ⊢
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have hprev := Nat.find_min (hright j) (show n < Nat.find (hright j) by omega)
      rw [schedule]
      split <;> omega

private def pref (w : ωSequence Label) (n : ℕ) : List Label := w.take n

private theorem pref_succ (w : ωSequence Label) (n : ℕ) :
    pref w (n + 1) = pref w n ++ [w n] := take_succ' n

private theorem input_pref {w : ωSequence Label} {x : ωSequence ℕ}
    (h : (w.map Prod.fst).Spells x) (n : ℕ) :
    input (pref w n) = x.take (input (pref w n)).length := by
  simpa [input, pref, map_take] using h.1 n

private theorem output_pref {w : ωSequence Label} {y : ωSequence ℕ}
    (h : (w.map Prod.snd).Spells y) (n : ℕ) :
    output (pref w n) = y.take (output (pref w n)).length := by
  simpa [output, pref, map_take] using h.1 n

private theorem input_prefix_mono (w : ωSequence Label) :
    Monotone (fun n => (input (pref w n)).length) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [pref_succ]

private def align (x : ωSequence ℕ) (p q i j : ℕ) : Cfg :=
  ((p, (x.take i).drop j), (q, (x.take j).drop i))

private theorem align_joined (x : ωSequence ℕ) (p q i j : ℕ) :
    joined (align x p q i j) (x.take i) (x.take j) := by
  rcases le_total i j with h | h
  · simp only [align, joined, List.drop_eq_nil_of_le (by simpa using h : (x.take i).length ≤ j),
      List.append_nil]
    simpa only [take_take, Nat.min_eq_right h] using List.take_append_drop i (x.take j)
  · simp only [align, joined, List.drop_eq_nil_of_le (by simpa using h : (x.take j).length ≤ i),
      List.append_nil]
    simpa only [take_take, Nat.min_eq_right h] using (List.take_append_drop j (x.take i)).symm

private theorem align_canonical (x : ωSequence ℕ) (p q i j : ℕ) :
    (align x p q i j).1.2 = [] ∨ (align x p q i j).2.2 = [] := by
  rcases le_total i j with h | h
  · exact Or.inl (List.drop_eq_nil_of_le (by simpa using h))
  · exact Or.inr (List.drop_eq_nil_of_le (by simpa using h))

private theorem joined_advance {s s' : Cfg} {u v a b : List ℕ}
    (hc : s.1.2 = [] ∨ s.2.2 = []) (h : joined s u v)
    (h' : joined s' (u ++ a) (v ++ b)) :
    joined s' (s.1.2 ++ a) (s.2.2 ++ b) := by
  rcases hc with hr | hr
  · simp only [joined, hr, List.append_nil] at h
    subst v
    apply List.append_cancel_left (as := u)
    simpa only [joined, hr, List.nil_append, List.append_assoc] using h'
  · simp only [joined, hr, List.append_nil] at h
    subst u
    apply List.append_cancel_left (as := v)
    simpa only [joined, hr, List.nil_append, List.append_assoc] using h'

private theorem align_advance_suffix {t : Table} {x : ωSequence ℕ}
    {i j : ℕ} {a : List ℕ} (hij : i ≤ j) (ha : a ∈ suffixes t)
    (hr : (x.take j).drop i ∈ suffixes t) (h : x.take (i + a.length) = x.take i ++ a) :
    (x.take (i + a.length)).drop j ∈ suffixes t ∧
      (x.take j).drop (i + a.length) ∈ suffixes t := by
  constructor
  · rw [h, List.drop_append, List.drop_eq_nil_of_le (by simpa using hij), List.nil_append]
    exact drop_mem_suffixes ha _
  · simpa only [List.drop_drop] using drop_mem_suffixes hr a.length

private theorem src_mem_names {t : Table} {e : Edge} (he : e ∈ t.edges) :
    e.1 ∈ names t := by
  simp only [names, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inl (Or.inr (List.mem_map_of_mem he)))

private theorem tgt_mem_names {t : Table} {e : Edge} (he : e ∈ t.edges) :
    e.2.2 ∈ names t := by
  simp only [names, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr (List.mem_map_of_mem he))

private theorem step_left {t : Table} {x : ωSequence ℕ} {p q i j r : ℕ} {l : Label}
    (he : (p, l, r) ∈ t.edges) (hij : i ≤ j)
    (hs : align x p q i j ∈ cfgs t) (h : x.take (i + l.1.length) = x.take i ++ l.1) :
    step t (align x p q i j) (true, p, l, r) (align x r q (i + l.1.length) j) := by
  have hc := align_canonical x p q i j
  have hh : joined (align x r q (i + l.1.length) j) (x.take i ++ l.1) (x.take j ++ []) := by
    simpa only [List.append_nil, ← h] using align_joined x r q (i + l.1.length) j
  obtain ⟨hr, hs'⟩ := align_advance_suffix hij (input_mem_suffixes he) (mem_cfgs.mp hs).2.2.2 h
  refine ⟨he, mem_cfgs.mpr ⟨tgt_mem_names he, hr, (mem_cfgs.mp hs).2.2.1, hs'⟩,
    hc, ⟨rfl, rfl, rfl⟩, ?_⟩
  simpa [input, onSide, edgesOnSide] using joined_advance hc (align_joined x p q i j) hh

private theorem step_right {t : Table} {x : ωSequence ℕ} {p q i j r : ℕ} {l : Label}
    (he : (q, l, r) ∈ t.edges) (hji : j ≤ i)
    (hs : align x p q i j ∈ cfgs t) (h : x.take (j + l.1.length) = x.take j ++ l.1) :
    step t (align x p q i j) (false, q, l, r) (align x p r i (j + l.1.length)) := by
  have hc := align_canonical x p q i j
  have hh : joined (align x p r i (j + l.1.length)) (x.take i ++ []) (x.take j ++ l.1) := by
    simpa only [List.append_nil, ← h] using align_joined x p r i (j + l.1.length)
  obtain ⟨hr, hs'⟩ := align_advance_suffix hji (input_mem_suffixes he) (mem_cfgs.mp hs).2.1 h
  refine ⟨he, mem_cfgs.mpr ⟨(mem_cfgs.mp hs).1, hs', tgt_mem_names he, hr⟩,
    hc, ⟨rfl, rfl, rfl⟩, ?_⟩
  simpa [input, onSide, edgesOnSide] using joined_advance hc (align_joined x p q i j) hh

-- A fair cycle visits an accepting state on each side, advances the common input,
-- and produces output on both sides.
private def good (t : Table) (k : ℕ) (m : Move) : Prop :=
  (k = 0 ∧ m.1 = true ∧ m.2.1 ∈ t.finalStates) ∨
  (k = 1 ∧ m.1 = false ∧ m.2.1 ∈ t.finalStates) ∨
  (k = 2 ∧ m.1 = true ∧ m.2.2.1.1 ≠ []) ∨
  (k = 3 ∧ m.1 = true ∧ m.2.2.1.2 ≠ []) ∨
  (k = 4 ∧ m.1 = false ∧ m.2.2.1.2 ≠ [])

private def fair (t : Table) (ms : List Move) : Prop :=
  ∀ k < 5, ∃ m ∈ ms, good t k m

private def mismatch (ms : List Move) : Prop :=
  ∃ k a b : ℕ, (output (tape true ms))[k]? = some a ∧
    (output (tape false ms))[k]? = some b ∧ a ≠ b

private def BadLasso (t : Table) : Prop :=
  ∃ (s p : Cfg) (pre stem loop : List Move),
    (productGraph t).MTr (start t) pre s ∧ mismatch pre ∧
    (productGraph t).MTr s stem p ∧ (productGraph t).MTr p loop p ∧ fair t loop

private theorem schedule_left_move {a b : ℕ → ℕ} (i : ℕ)
    (hh : ∀ i, ∃ n, (schedule a b n).1 = i) :
    ∃ n, (schedule a b n).1 = i ∧ a (schedule a b n).1 ≤ b (schedule a b n).2 := by
  classical
  have h : ∃ n, i < (schedule a b n).1 := by
    obtain ⟨n, hn⟩ := hh (i + 1)
    exact ⟨n, by omega⟩
  have hs := Nat.find_spec h
  generalize hn : Nat.find h = n at hs
  cases n with
  | zero => simp [schedule] at hs
  | succ n =>
    have hp := Nat.find_min h (show n < Nat.find h by omega)
    rw [schedule] at hs
    split at hs
    · rename_i hmove
      exact ⟨n, by dsimp at hs; omega, hmove⟩
    · dsimp at hs
      omega

private theorem schedule_right_move {a b : ℕ → ℕ} (j : ℕ)
    (hh : ∀ j, ∃ n, (schedule a b n).2 = j) :
    ∃ n, (schedule a b n).2 = j ∧ ¬ a (schedule a b n).1 ≤ b (schedule a b n).2 := by
  classical
  have h : ∃ n, j < (schedule a b n).2 := by
    obtain ⟨n, hn⟩ := hh (j + 1)
    exact ⟨n, by omega⟩
  have hs := Nat.find_spec h
  generalize hn : Nat.find h = n at hs
  cases n with
  | zero => simp [schedule] at hs
  | succ n =>
    have hp := Nat.find_min h (show n < Nat.find h by omega)
    rw [schedule] at hs
    split at hs
    · dsimp at hs
      omega
    · rename_i hmove
      exact ⟨n, by dsimp at hs; omega, hmove⟩

private theorem often_nonempty {w : ωSequence Label} {f : Label → List ℕ} {x : ωSequence ℕ}
    (h : (w.map f).Spells x) : ∀ n, ∃ j ≥ n, f (w j) ≠ [] := by
  intro n
  by_contra! hn
  let b := w.map f
  have hex (k : ℕ) : (b.take (n + k)).flatten = (b.take n).flatten := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, take_succ', List.flatten_append, ih]
      simp [b, hn (n + k) (by omega)]
  obtain ⟨j, hj⟩ := h.2 ((b.take n).flatten.length + 1)
  change _ ≤ (b.take j).flatten.length at hj
  have hf : (b.take j).flatten <+: (b.take (n + j)).flatten := by
    obtain ⟨r, hr⟩ := take_prefix_take_left j (n + j) b (by omega)
    exact ⟨r.flatten, by rw [← List.flatten_append, hr]⟩
  rw [hex] at hf
  have := hf.length_le
  omega

private theorem synchronized {t : Table} {x y z : ωSequence ℕ}
    (hy : t.Realizes x y) (hz : t.Realizes x z) :
    ∃ (ss : ωSequence Cfg) (ms : ωSequence Move),
      ss 0 = start t ∧ (∀ n, ss n ∈ cfgs t) ∧ (productGraph t).OmegaExecution ss ms ∧
      (∀ k < 5, ∀ n, ∃ j ≥ n, good t k (ms j)) ∧
      (∀ k, ∃ n, (output (tape true (ms.take n)))[k]? = some (y k) ∧
        (output (tape false (ms.take n)))[k]? = some (z k)) := by
  obtain ⟨ls, ⟨ps, hr, hf⟩, hx, hy⟩ := hy
  obtain ⟨rs, ⟨qs, hr', hf'⟩, hx', hz⟩ := hz
  let a := fun n => (input (pref ls n)).length
  let b := fun n => (input (pref rs n)).length
  let i := fun n => (schedule a b n).1
  let j := fun n => (schedule a b n).2
  let left := fun n => ((ps n).val, ls n, (ps (n + 1)).val)
  let right := fun n => ((qs n).val, rs n, (qs (n + 1)).val)
  let ss : ωSequence Cfg := ⟨fun n =>
    align x (ps (i n)).val (qs (j n)).val (a (i n)) (b (j n))⟩
  let ms : ωSequence Move := ⟨fun n =>
    if a (i n) ≤ b (j n) then (true, left (i n)) else (false, right (j n))⟩
  have hi (n : ℕ) : a (n + 1) = a n + (ls n).1.length := by simp [a, pref_succ, input]
  have hj (n : ℕ) : b (n + 1) = b n + (rs n).1.length := by simp [b, pref_succ, input]
  have hli (n : ℕ) : x.take (a (n + 1)) = x.take (a n) ++ (ls n).1 := by
    rw [← input_pref hx (n + 1), ← input_pref hx n]
    simp [pref_succ, input]
  have hri (n : ℕ) : x.take (b (n + 1)) = x.take (b n) ++ (rs n).1 := by
    rw [← input_pref hx' (n + 1), ← input_pref hx' n]
    simp [pref_succ, input]
  have h0 : ss 0 = start t := by
    have hp : (ps 0).val = t.initial := hr.start
    have hq : (qs 0).val = t.initial := hr'.start
    simp [ss, i, j, schedule, a, b, input, pref, align, start, hp, hq]
  have he (n : ℕ) (hs : ss n ∈ cfgs t) : step t (ss n) (ms n) (ss (n + 1)) := by
    by_cases h : a (i n) ≤ b (j n)
    · have hh := step_left (hr.trans (i n)) h hs (by rw [← hi]; exact hli (i n))
      simpa only [ss, ms, i, j, get_fun, schedule, ite_eq_left h, hi, left] using hh
    · have hh := step_right (hr'.trans (j n)) (by omega) hs (by rw [← hj]; exact hri (j n))
      simpa only [ss, ms, i, j, get_fun, schedule, ite_eq_right h, hj, right] using hh
  have hs (n : ℕ) : ss n ∈ cfgs t := by
    induction n with
    | zero => rw [h0]; simp [mem_cfgs, start, names, suffixes]
    | succ n ih => exact (he n ih).2.1
  have ht (n : ℕ) :
      tape true (ms.take n) = pref ls (i n) ∧ tape false (ms.take n) = pref rs (j n) := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [take_succ', tape_append, tape_append, ih.1, ih.2]
      by_cases h : a (i n) ≤ b (j n)
      · simp [ms, h, i, j, schedule, tape, trace, edgesOnSide, left, pref_succ]
      · simp [ms, h, i, j, schedule, tape, trace, edgesOnSide, right, pref_succ]
  have ha : Monotone a := input_prefix_mono ls
  have hb : Monotone b := input_prefix_mono rs
  have hua : ∀ k, ∃ n, k ≤ a n := by
    simpa [a, input, pref, map_take] using hx.2
  have hub : ∀ k, ∃ n, k ≤ b n := by
    simpa [b, input, pref, map_take] using hx'.2
  have hits := schedule_hits ha hb hua hub
  have followLeft (P : Edge → Prop) (hp : ∀ k, ∃ l ≥ k, P (left l)) (n : ℕ) :
      ∃ m ≥ n, (ms m).1 = true ∧ P (ms m).2 := by
    obtain ⟨l, hl, hp⟩ := hp (i n + 1)
    obtain ⟨m, hm, hstep⟩ := schedule_left_move l hits.1
    have hmn : n ≤ m := by
      by_contra! hn
      have hle : i m ≤ i n := (schedule_mono a b).1 hn.le
      change i m = l at hm
      omega
    refine ⟨m, hmn, ?_⟩
    have hms : ms m = (true, left l) := by
      change (if a (schedule a b m).1 ≤ b (schedule a b m).2 then
        (true, left (schedule a b m).1) else (false, right (schedule a b m).2)) = _
      rw [ite_eq_left hstep, hm]
    rw [hms]
    exact ⟨rfl, hp⟩
  have followRight (P : Edge → Prop) (hp : ∀ k, ∃ l ≥ k, P (right l)) (n : ℕ) :
      ∃ m ≥ n, (ms m).1 = false ∧ P (ms m).2 := by
    obtain ⟨l, hl, hp⟩ := hp (j n + 1)
    obtain ⟨m, hm, hstep⟩ := schedule_right_move l hits.2
    have hmn : n ≤ m := by
      by_contra! hn
      have hle : j m ≤ j n := (schedule_mono a b).2 hn.le
      change j m = l at hm
      omega
    refine ⟨m, hmn, ?_⟩
    have hms : ms m = (false, right l) := by
      change (if a (schedule a b m).1 ≤ b (schedule a b m).2 then
        (true, left (schedule a b m).1) else (false, right (schedule a b m).2)) = _
      rw [ite_eq_right hstep, hm]
    rw [hms]
    exact ⟨rfl, hp⟩
  refine ⟨ss, ms, h0, hs, fun n => he n (hs n), ?_, ?_⟩
  · intro k hk n
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨m, hm, hg⟩ := followLeft (fun e => e.1 ∈ t.finalStates) (frequently_atTop.mp hf) n
      exact ⟨m, hm, Or.inl ⟨rfl, hg⟩⟩
    · obtain ⟨m, hm, hg⟩ := followRight (fun e => e.1 ∈ t.finalStates) (frequently_atTop.mp hf') n
      exact ⟨m, hm, Or.inr (Or.inl ⟨rfl, hg⟩)⟩
    · obtain ⟨m, hm, hg⟩ := followLeft (fun e => e.2.1.1 ≠ []) (often_nonempty hx) n
      exact ⟨m, hm, Or.inr (Or.inr (Or.inl ⟨rfl, hg⟩))⟩
    · obtain ⟨m, hm, hg⟩ := followLeft (fun e => e.2.1.2 ≠ []) (often_nonempty hy) n
      exact ⟨m, hm, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hg⟩)))⟩
    · obtain ⟨m, hm, hg⟩ := followRight (fun e => e.2.1.2 ≠ []) (often_nonempty hz) n
      exact ⟨m, hm, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hg⟩)))⟩
  · intro k
    obtain ⟨l, hl⟩ := hy.2 (k + 1)
    obtain ⟨r, hr⟩ := hz.2 (k + 1)
    obtain ⟨m, hm⟩ := hits.1 l
    obtain ⟨n, hn⟩ := hits.2 r
    have hl' : l ≤ i (max m n) := hm ▸ (schedule_mono a b).1 (le_max_left m n)
    have hr' : r ≤ j (max m n) := hn ▸ (schedule_mono a b).2 (le_max_right m n)
    have outMono (w : ωSequence Label) : Monotone (fun k => (output (pref w k)).length) := by
      apply monotone_nat_of_le_succ
      intro k
      simp [pref_succ]
    refine ⟨max m n, ?_, ?_⟩
    · rw [(ht _).1, output_pref hy]
      exact getElem?_take (lt_of_lt_of_le (by simpa [pref, output, map_take] using hl)
        (outMono _ hl'))
    · rw [(ht _).2, output_pref hz]
      exact getElem?_take (lt_of_lt_of_le (by simpa [pref, output, map_take] using hr)
        (outMono _ hr'))

/-! ## Finite lasso witnesses -/

private theorem extract_mem {α : Type*} (xs : ωSequence α) {i j k : ℕ}
    (hk : i ≤ k) (hj : k < j) : xs k ∈ xs.extract i j := by
  apply List.mem_iff_getElem.mpr
  refine ⟨k - i, by rw [length_extract]; omega, ?_⟩
  rw [get_extract (by omega : k - i < j - i), Nat.add_sub_of_le hk]

private theorem badLasso_of_not_functional {t : Table} (h : ¬ t.Functional) : BadLasso t := by
  classical
  have hw : ∃ x y z, t.Realizes x y ∧ t.Realizes x z ∧ y ≠ z := by
    by_contra! hn
    apply h
    intro x y z hy hz
    exact hn x y z hy hz
  obtain ⟨x, y, z, hy, hz, hne⟩ := hw
  obtain ⟨ss, ms, hs, hmem, he, hfair, hprefix⟩ := synchronized hy hz
  have hdiff : ∃ k, y k ≠ z k := by
    by_contra! hh
    exact hne (ωSequence.ext hh)
  obtain ⟨k, hk⟩ := hdiff
  obtain ⟨n, hn, hn'⟩ := hprefix k
  let ss' : ωSequence ↥(cfgs t).toFinset := ⟨fun i => ⟨ss i, List.mem_toFinset.mpr (hmem i)⟩⟩
  have hf : ∃ᶠ j in atTop, ss' j ∈ (Set.univ : Set ↥(cfgs t).toFinset) :=
    Frequently.of_forall fun _ => Set.mem_univ _
  obtain ⟨p, _, hp⟩ := frequently_in_finite_type.mp hf
  have hp' := frequently_atTop.mp (hp.mono fun j hj =>
    show ss j = p.val from congrArg Subtype.val hj)
  obtain ⟨i, hi, hsi⟩ := hp' n
  have hgood (k : Fin 5) : ∃ j ≥ i, good t k (ms j) := hfair k k.isLt i
  choose pos hpos hgood using hgood
  obtain ⟨j, hj, hsj⟩ := hp' (1 + ∑ k : Fin 5, pos k)
  have hlt (k : Fin 5) : pos k < j := by
    have hh : pos k ≤ ∑ r : Fin 5, pos r := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
    omega
  refine ⟨ss n, p.val, ms.take n, ms.extract n i, ms.extract i j, ?_,
    ⟨k, y k, z k, hn, hn', hk⟩, ?_, ?_, ?_⟩
  · simpa [ωSequence.extract, hs] using he.extract_mTr (Nat.zero_le n)
  · simpa only [hsi] using he.extract_mTr hi
  · simpa only [hsi, hsj] using he.extract_mTr (show i ≤ j from (hpos 0).trans (hlt 0).le)
  · intro k hk
    exact ⟨ms (pos ⟨k, hk⟩), extract_mem ms (hpos _) (hlt _), hgood ⟨k, hk⟩⟩

private def repeated {α : Type*} (v : List α) : ℕ → List α
  | 0 => []
  | n + 1 => repeated v n ++ v

private theorem repeated_length {α : Type*} (v : List α) (n : ℕ) :
    (repeated v n).length = n * v.length := by
  induction n with
  | zero => simp [repeated]
  | succ n ih => simp [repeated, ih, Nat.succ_mul]

private theorem periodic_prefix {α : Type*} [Inhabited α] (u v : List α) (hn : v ≠ [])
    (n : ℕ) : (u ++ω (const v).flatten).take (u.length + n * v.length) = u ++ repeated v n := by
  have hpos (k : ℕ) : 0 < ((const v : ωSequence (List α)) k).length :=
    List.length_pos_of_ne_nil hn
  have hlen (k : ℕ) : (const v).cumLen k = k * v.length := by
    induction k with
    | zero => simp
    | succ k ih => simp [cumLen_succ, ih, Nat.succ_mul]
  have hflat (k : ℕ) : ((const v).take k).flatten = repeated v k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [take_succ', repeated, ih]
  rw [← hlen, ← append_take, ← flatten_take hpos, hflat]

private theorem spells_of_unbounded {f : ωSequence (List ℕ)}
    (h : ∀ k, ∃ n, k ≤ (f.take n).flatten.length) :
    ∃ w : ωSequence ℕ, f.Spells w := by
  classical
  let w : ωSequence ℕ := ⟨fun k => ((f.take (Nat.find (h (k + 1)))).flatten)[k]'(by
    have hh := Nat.find_spec (h (k + 1)); omega)⟩
  refine ⟨w, fun n => List.ext_getElem (by simp) fun k hk _ => ?_, h⟩
  rw [take_get]
  let j := Nat.find (h (k + 1))
  have hj : k < (f.take j).flatten.length := Nat.find_spec (h (k + 1))
  have prefFlat {i j : ℕ} (hij : i ≤ j) : (f.take i).flatten <+: (f.take j).flatten := by
    obtain ⟨v, hv⟩ := take_prefix_take_left i j f hij
    exact ⟨v.flatten, by rw [← List.flatten_append, hv]⟩
  change (f.take n).flatten[k] = (f.take j).flatten[k]
  rcases le_total n j with hnj | hjn
  · obtain ⟨v, hv⟩ := prefFlat hnj
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hk, ← List.getElem?_eq_getElem hj,
      ← hv, List.getElem?_append_left hk]
  · obtain ⟨v, hv⟩ := prefFlat hjn
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hk, ← List.getElem?_eq_getElem hj,
      ← hv, List.getElem?_append_left hj]

private theorem lasso_accepts {t : Table} {p : ℕ} {u v : List Edge}
    (hu : (originalGraph t).MTr t.initial u p) (hv : (originalGraph t).MTr p v p)
    (hacc : ∃ e ∈ v, e.1 ∈ t.finalStates) :
    ωAcceptor.Accepts t.toBuchi ((u ++ω (const v).flatten).map fun e => e.2.1) := by
  obtain ⟨e, hem, hef⟩ := hacc
  have hne : v ≠ [] := List.ne_nil_of_mem hem
  have hpos (k : ℕ) : 0 < ((const v : ωSequence (List Edge)) k).length :=
    List.length_pos_of_ne_nil hne
  obtain ⟨ss, hss, hs⟩ := LTS.OmegaExecution.flatten_mTr (ts := const p)
    (μls := const v) (fun _ => hv) hpos
  obtain ⟨qs, hq, hq0, _, _⟩ := hss.append hu (by simpa using hs 0)
  have hmem (n : ℕ) : qs n ∈ t.states := by
    rw [← (hq n).2.1]
    exact List.mem_toFinset.mpr (src_mem_names (hq n).1)
  let as : ωSequence ↥t.states := ⟨fun n => ⟨qs n, hmem n⟩⟩
  refine ⟨as, ⟨hq0, fun n => ?_⟩, frequently_atTop.mpr fun n => ?_⟩
  · have h := hq n
    change (qs n, ((u ++ω (const v).flatten) n).2.1, qs (n + 1)) ∈ t.edges
    have hh := h.1
    rw [← h.2.1, ← h.2.2]
    exact hh
  · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hem
    let k := u.length + (const v).cumLen n + i
    have hge : n ≤ k := (cumLen_strictMono hpos).id_le n |>.trans (by dsimp [k]; omega)
    refine ⟨k, hge, ?_⟩
    have heq : (u ++ω (const v).flatten) k = e := by
      rw [get_append_right' (show u.length ≤ k by dsimp [k]; omega)]
      have hsub : k - u.length = (const v).cumLen n + i := by dsimp [k]; omega
      rw [hsub, flatten_get_add _ hi hpos]
      exact hie
    change qs k ∈ t.finalStates
    rw [← (hq k).2.1, heq]
    exact hef

@[simp] private theorem trace_append (side : Bool) (as bs : List Move) :
    trace side (as ++ bs) = trace side as ++ trace side bs := by simp [trace]

private theorem mem_trace {m : Move} {ms : List Move} (hm : m ∈ ms) :
    m.2 ∈ trace m.1 ms :=
  List.mem_flatMap.mpr ⟨m, hm, by simp [edgesOnSide]⟩

private theorem trace_repeated (side : Bool) (ms : List Move) (n : ℕ) :
    trace side (repeated ms n) = repeated (trace side ms) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeated, ih]

private def concatenate {α : Type*} (f : α → List ℕ) (w : List α) : List ℕ :=
  (w.map f).flatten

@[simp] private theorem concatenate_append {α : Type*} (f : α → List ℕ) (u v : List α) :
    concatenate f (u ++ v) = concatenate f u ++ concatenate f v := by simp [concatenate]

private theorem concatenate_repeated {α : Type*} (f : α → List ℕ) (v : List α) (n : ℕ) :
    concatenate f (repeated v n) = repeated (concatenate f v) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeated, ih]

private theorem concatenate_ne_nil {α : Type*} {f : α → List ℕ} {v : List α} {e : α}
    (he : e ∈ v) (h : f e ≠ []) : concatenate f v ≠ [] := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h
  have : b ∈ concatenate f v := List.mem_flatten.mpr ⟨f e, List.mem_map_of_mem he, hb⟩
  exact List.ne_nil_of_mem this

private theorem len_le_cycle {α : Type*} {v : List α} (hv : v ≠ []) (n : ℕ) :
    n ≤ (repeated v n).length := by
  rw [repeated_length]
  simpa using Nat.mul_le_mul_left n (List.length_pos_of_ne_nil hv)

private theorem periodic_spells (u v : List Edge) (f : Edge → List ℕ)
    (h : concatenate f v ≠ []) :
    ∃ x, (((u ++ω (const v).flatten).map f).Spells x) ∧
      ∀ n, let w := concatenate f (u ++ repeated v n); w = x.take w.length := by
  have hv : v ≠ [] := by rintro rfl; exact h rfl
  let bs := (u ++ω (const v).flatten).map f
  have hcut (n : ℕ) :
      (bs.take (u.length + n * v.length)).flatten = concatenate f (u ++ repeated v n) := by
    rw [← map_take, periodic_prefix u v hv]
    rfl
  obtain ⟨x, hx⟩ := spells_of_unbounded (f := bs) (by
    intro n
    refine ⟨u.length + n * v.length, ?_⟩
    rw [hcut, concatenate_append, concatenate_repeated, List.length_append]
    exact (len_le_cycle h n).trans (Nat.le_add_left _ _))
  exact ⟨x, hx, fun n => by simpa only [hcut] using hx.1 (u.length + n * v.length)⟩

private theorem not_functional_of_badLasso {t : Table} (h : BadLasso t) : ¬ t.Functional := by
  obtain ⟨s, p, pre, stem, loop, hp, hdiff, hs, hc, hf⟩ := h
  let u := pre ++ stem
  have hu := hp.comp _ hs
  have hprefix := path_tapes hu
  have hcycle := path_tapes hc
  have hjoin (n : ℕ) :
      joined p (input (tape true (u ++ repeated loop n)))
        (input (tape false (u ++ repeated loop n))) := by
    induction n with
    | zero =>
      simpa [repeated, u] using path_joined hu [] [] (by rfl)
    | succ n ih =>
      simpa only [repeated, List.append_assoc, tape_append, input_append] using
        path_joined hc _ _ ih
  have hlen : (input (tape true loop)).length = (input (tape false loop)).length := by
    have h0 := congrArg List.length (hjoin 0)
    have h1 := congrArg List.length (hjoin 1)
    simp [repeated, List.length_append] at h0 h1
    omega
  have leftIn : concatenate (fun e => e.2.1.1) (trace true loop) ≠ [] := by
    obtain ⟨m, hm, hg⟩ := hf 2 (by decide)
    have hmove : m.1 = true ∧ m.2.2.1.1 ≠ [] := by simpa [good] using hg
    have he := mem_trace hm
    rw [hmove.1] at he
    exact concatenate_ne_nil he hmove.2
  have rightIn : concatenate (fun e => e.2.1.1) (trace false loop) ≠ [] := by
    have hl : 0 < (input (tape true loop)).length := by
      simpa [input, tape, concatenate, Function.comp_def] using List.length_pos_of_ne_nil leftIn
    have hr : 0 < (input (tape false loop)).length := hlen ▸ hl
    exact List.ne_nil_of_length_pos (by
      simpa [input, tape, concatenate, Function.comp_def] using hr)
  have leftOut : concatenate (fun e => e.2.1.2) (trace true loop) ≠ [] := by
    obtain ⟨m, hm, hg⟩ := hf 3 (by decide)
    have hmove : m.1 = true ∧ m.2.2.1.2 ≠ [] := by simpa [good] using hg
    have he := mem_trace hm
    rw [hmove.1] at he
    exact concatenate_ne_nil he hmove.2
  have rightOut : concatenate (fun e => e.2.1.2) (trace false loop) ≠ [] := by
    obtain ⟨m, hm, hg⟩ := hf 4 (by decide)
    have hmove : m.1 = false ∧ m.2.2.1.2 ≠ [] := by simpa [good] using hg
    have he := mem_trace hm
    rw [hmove.1] at he
    exact concatenate_ne_nil he hmove.2
  have leftAcc : ∃ e ∈ trace true loop, e.1 ∈ t.finalStates := by
    obtain ⟨m, hm, hg⟩ := hf 0 (by decide)
    have hmove : m.1 = true ∧ m.2.1 ∈ t.finalStates := by simpa [good] using hg
    have he := mem_trace hm
    rw [hmove.1] at he
    exact ⟨m.2, he, hmove.2⟩
  have rightAcc : ∃ e ∈ trace false loop, e.1 ∈ t.finalStates := by
    obtain ⟨m, hm, hg⟩ := hf 1 (by decide)
    have hmove : m.1 = false ∧ m.2.1 ∈ t.finalStates := by simpa [good] using hg
    have he := mem_trace hm
    rw [hmove.1] at he
    exact ⟨m.2, he, hmove.2⟩
  obtain ⟨x₁, hx₁, hix₁⟩ := periodic_spells (trace true u) (trace true loop) _ leftIn
  obtain ⟨x₂, hx₂, hix₂⟩ := periodic_spells (trace false u) (trace false loop) _ rightIn
  obtain ⟨y₁, hy₁, hoy₁⟩ := periodic_spells (trace true u) (trace true loop) _ leftOut
  obtain ⟨y₂, hy₂, hoy₂⟩ := periodic_spells (trace false u) (trace false loop) _ rightOut
  have hin (side : Bool) (n : ℕ) :
      input (tape side (u ++ repeated loop n)) =
        concatenate (fun e => e.2.1.1) (trace side u ++ repeated (trace side loop) n) := by
    simp [input, tape, concatenate, trace_repeated, Function.comp_def]
  have heq : x₁ = x₂ := by
    apply take_theorem
    intro k
    let l := input (tape true (u ++ repeated loop k))
    let r := input (tape false (u ++ repeated loop k))
    have hl : k ≤ l.length := by
      dsimp only [l]
      rw [hin, concatenate_append, concatenate_repeated, List.length_append]
      exact (len_le_cycle leftIn k).trans (Nat.le_add_left _ _)
    have hr : k ≤ r.length := by
      dsimp only [r]
      rw [hin, concatenate_append, concatenate_repeated, List.length_append]
      exact (len_le_cycle rightIn k).trans (Nat.le_add_left _ _)
    have hll : l = x₁.take l.length := by simpa only [l, hin] using hix₁ k
    have hrr : r = x₂.take r.length := by simpa only [r, hin] using hix₂ k
    have htake : l.take k = r.take k := by
      have hh := congrArg (List.take k) (hjoin k)
      change (l ++ p.2.2).take k = (r ++ p.1.2).take k at hh
      simpa only [List.take_append_of_le_length hl, List.take_append_of_le_length hr] using hh
    rw [hll, hrr, take_take, take_take, Nat.min_eq_right hl, Nat.min_eq_right hr] at htake
    exact htake
  have hout (side : Bool) (w : ωSequence ℕ)
      (hw : concatenate (fun e => e.2.1.2) (trace side u ++ repeated (trace side loop) 0) =
        w.take (concatenate (fun e => e.2.1.2)
          (trace side u ++ repeated (trace side loop) 0)).length)
      {k b : ℕ} (hb : (output (tape side pre))[k]? = some b) : w k = b := by
    have hlen : k < (output (tape side pre)).length := List.getElem?_eq_some_iff.mp hb |>.1
    have hh : output (tape side u) = w.take (output (tape side u)).length := by
      have hconcat : output (tape side u) = concatenate (fun e => e.2.1.2) (trace side u) := by
        unfold output tape concatenate
        rw [List.map_map]
        rfl
      rw [hconcat]
      simpa only [repeated, List.append_nil] using hw
    have hg := getElem?_take (s := w) (n := (output (tape side u)).length)
      (k := k) (show k < (output (tape side u)).length by
        simpa [u] using hlen.trans_le (Nat.le_add_right _ (output (tape side stem)).length))
    rw [← hh] at hg
    simp only [u, tape_append, output_append, List.getElem?_append_left hlen, hb] at hg
    exact (Option.some.inj hg).symm
  have hr₁ : t.Realizes x₁ y₁ :=
    ⟨_, lasso_accepts hprefix.1 hcycle.1 leftAcc, hx₁, hy₁⟩
  have hr₂ : t.Realizes x₂ y₂ :=
    ⟨_, lasso_accepts hprefix.2 hcycle.2 rightAcc, hx₂, hy₂⟩
  intro hfun
  have hy := hfun hr₁ (heq.symm ▸ hr₂)
  obtain ⟨k, b, c, hb, hc, hne⟩ := hdiff
  exact hne ((hout true y₁ (hoy₁ 0) hb).symm.trans
    ((congrArg (fun w : ωSequence ℕ => w k) hy).trans (hout false y₂ (hoy₂ 0) hc)))

/-! ## Walks with zero total counter change -/

-- Saturation on pairs of vertices detects walks of weight zero.
private abbrev Arc (V : Type*) := V × ℤ × V

private def arcGraph {V : Type*} (es : List (Arc V)) : LTS V ℤ :=
  ⟨fun p w q => (p, w, q) ∈ es⟩

private inductive Balanced {V : Type*} (es : List (Arc V)) : V → V → Prop
  | refl (p : V) : Balanced es p p
  | zero {p q} : (p, 0, q) ∈ es → Balanced es p q
  | trans {p q r} : Balanced es p q → Balanced es q r → Balanced es p r
  | wrap {p q r s w} : (p, w, q) ∈ es → Balanced es q r →
      (r, -w, s) ∈ es → Balanced es p s

private theorem balanced_sound {V : Type*} {es : List (Arc V)} {p q : V}
    (h : Balanced es p q) : ∃ ws, (arcGraph es).MTr p ws q ∧ ws.sum = 0 := by
  induction h with
  | refl => exact ⟨[], .refl, rfl⟩
  | zero he => exact ⟨[0], LTS.MTr.single _ he, by simp⟩
  | trans _ _ ih ih' =>
    obtain ⟨xs, hx, hs⟩ := ih
    obtain ⟨ys, hy, ht⟩ := ih'
    exact ⟨xs ++ ys, hx.comp _ hy, by simp [List.sum_append, hs, ht]⟩
  | @wrap _ _ _ _ w he _ hf ih =>
    obtain ⟨xs, hx, hs⟩ := ih
    exact ⟨w :: xs ++ [-w], .stepL he (hx.stepR _ hf), by simp [List.sum_append, hs]⟩

private theorem unit_difference_split {w : ℤ} {ws : List ℤ}
    (hw : w = 1 ∨ w = -1) (hs : ws.sum = w)
    (hu : ∀ q ∈ ws, -1 ≤ q ∧ q ≤ 1) :
    ∃ xs ys, ws = xs ++ w :: ys ∧ xs.sum = 0 ∧ ys.sum = 0 := by
  classical
  have hex : ∃ n, 1 ≤ w * (ws.take n).sum := by
    refine ⟨ws.length, ?_⟩
    rcases hw with rfl | rfl <;> simp [hs]
  have hspec := Nat.find_spec hex
  generalize hn : Nat.find hex = n at hspec
  cases n with
  | zero => simp at hspec
  | succ k =>
    have hkl : k < ws.length := by
      by_contra! hh
      have := Nat.find_min hex (show ws.length < Nat.find hex by omega)
      simp only [List.take_length] at this
      rcases hw with rfl | rfl <;> simp [hs] at this
    have hprev := Nat.find_min hex (show k < Nat.find hex by omega)
    have hsplit : ws = ws.take k ++ ws[k] :: ws.drop (k + 1) := by
      rw [← List.drop_eq_getElem_cons hkl, List.take_append_drop]
    have htake : ws.take (k + 1) = ws.take k ++ [ws[k]] :=
      List.take_succ_eq_append_getElem hkl
    have hunit := hu ws[k] (List.getElem_mem hkl)
    rw [htake, List.sum_append, List.sum_singleton] at hspec
    have htotal : ws.sum = (ws.take k).sum + (ws[k] + (ws.drop (k + 1)).sum) := by
      simpa only [List.sum_append, List.sum_cons] using congrArg List.sum hsplit
    have he : ws[k] = w ∧ (ws.take k).sum = 0 ∧ (ws.drop (k + 1)).sum = 0 := by
      rcases hw with rfl | rfl <;> simp at hprev hspec <;> omega
    exact ⟨_, _, by rw [← he.1]; exact hsplit, he.2⟩

private theorem balanced_complete {V : Type*} {es : List (Arc V)}
    (hunit : ∀ e ∈ es, -1 ≤ e.2.1 ∧ e.2.1 ≤ 1)
    {p q : V} {ws : List ℤ} (h : (arcGraph es).MTr p ws q) (hs : ws.sum = 0) :
    Balanced es p q := by
  induction hn : ws.length using Nat.strong_induction_on generalizing ws p q with
  | ind n ih =>
    cases ws with
    | nil => cases h; exact .refl _
    | cons w ws =>
      obtain ⟨r, he, hr⟩ := LTS.MTr.cons_iff.mp h
      have hwe : (p, w, r) ∈ es := he
      by_cases hz : w = 0
      · subst w
        have hsum : ws.sum = 0 := by simpa using hs
        exact .trans (.zero hwe) (ih ws.length (by simp at hn; omega) hr hsum rfl)
      have hwr : -w = 1 ∨ -w = -1 := by
        have := hunit _ hwe
        dsimp at this
        omega
      have unitPath {a b} {vs} (hh : (arcGraph es).MTr a vs b)
          (z : ℤ) (hz' : z ∈ vs) : -1 ≤ z ∧ z ≤ 1 := by
        induction hh with
        | refl => simp at hz'
        | stepL htr _ ih' =>
          rcases List.mem_cons.mp hz' with rfl | hz'
          · exact hunit _ htr
          · exact ih' hz'
      have hsum : ws.sum = -w := by simp only [List.sum_cons] at hs; omega
      obtain ⟨xs, ys, rfl, hx, hy⟩ := unit_difference_split hwr hsum (unitPath hr)
      obtain ⟨s, hleft, hright⟩ := hr.split
      obtain ⟨a, hlast, hev⟩ := LTS.MTr.cons_iff.mp hright
      exact .trans (.wrap hwe (ih xs.length (by simp at hn; omega) hleft hx rfl) hlast)
        (ih ys.length (by simp at hn; omega) hev hy rfl)

open Encodable Computability Decidability

private def opposite (w v : ℤ) : Prop :=
  (w = 0 ∧ v = 0) ∨ (w = 1 ∧ v = -1) ∨ (w = -1 ∧ v = 1)

private instance (w v : ℤ) : Decidable (opposite w v) := by
  unfold opposite
  infer_instance

private theorem opposite_iff {w v : ℤ} (hw : -1 ≤ w ∧ w ≤ 1) :
    opposite w v ↔ w = -v := by
  unfold opposite
  omega

private def roundCondition {V : Type*} [Primcodable V]
    (vs : List V) (es : List (Arc V)) (R : List ℕ) (p q : V) : Prop :=
  p = q ∨ (p, 0, q) ∈ es ∨
    (∃ r ∈ vs, encode (p, r) ∈ R ∧ encode (r, q) ∈ R) ∨
    ∃ e ∈ es, ∃ f ∈ es, e.1 = p ∧ f.2.2 = q ∧ opposite e.2.1 f.2.1 ∧
      encode (e.2.2, f.1) ∈ R

private def roundB {V : Type*} [Primcodable V] [DecidableEq V]
    (vs : List V) (es : List (Arc V)) (R : List ℕ) (p q : V) : Bool :=
  decide (p = q) || decide ((p, 0, q) ∈ es) ||
    vs.any (fun r => memB R (encode (p, r)) && memB R (encode (r, q))) ||
    es.any (fun e => es.any fun f => decide (e.1 = p) && decide (f.2.2 = q) &&
      decide (opposite e.2.1 f.2.1) && memB R (encode (e.2.2, f.1)))

private theorem roundB_iff {V : Type*} [Primcodable V] [DecidableEq V]
    (vs : List V) (es : List (Arc V)) (R : List ℕ) (p q : V) :
    roundB vs es R p q = true ↔ roundCondition vs es R p q := by
  simp [roundB, roundCondition, List.any_eq_true, memB_iff, or_assoc, and_assoc]

private def balanceRound {V : Type*} [Primcodable V]
    (vs : List V) (es : List (Arc V)) (R : List ℕ) : List ℕ :=
  letI := Encodable.decidableEqOfEncodable V
  (pairs vs vs).filterMap fun (p, q) =>
    if roundB vs es R p q then some (encode (p, q)) else none

private theorem mem_balanceRound {V : Type*} [Primcodable V]
    {vs : List V} {es : List (Arc V)} {R : List ℕ} {n : ℕ} :
    n ∈ balanceRound vs es R ↔
      ∃ p ∈ vs, ∃ q ∈ vs, n = encode (p, q) ∧ roundCondition vs es R p q := by
  let _ := Encodable.decidableEqOfEncodable V
  simp only [balanceRound, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p,q⟩, hmem, he⟩
    obtain ⟨hp,hq⟩ := mem_pairs.mp hmem
    cases h : roundB vs es R p q
    · rw [h] at he
      cases he
    · rw [h] at he
      exact ⟨p,hp,q,hq,(Option.some.inj he).symm, (roundB_iff _ _ _ _ _).mp h⟩
  · rintro ⟨p,hp,q,hq,rfl,h⟩
    exact ⟨(p,q),mem_pairs.mpr ⟨hp,hq⟩,
      ite_eq_left ((roundB_iff _ _ _ _ _).mpr h)⟩

private def balanceTable {V : Type*} [Primcodable V] (vs : List V) (es : List (Arc V)) :
    List ℕ := (balanceRound vs es)^[ (pairs vs vs).length ] []

private theorem mem_balanceTable {V : Type*} [Primcodable V]
    {vs : List V} {es : List (Arc V)} {p q : V} (hp : p ∈ vs) (hq : q ∈ vs)
    (he : ∀ e ∈ es, e.1 ∈ vs ∧ e.2.2 ∈ vs)
    (hunit : ∀ e ∈ es, -1 ≤ e.2.1 ∧ e.2.1 ≤ 1) :
    encode (p,q) ∈ balanceTable vs es ↔ Balanced es p q := by
  have hmono (G G' : List ℕ) (h : G ⊆ G') : balanceRound vs es G ⊆ balanceRound vs es G' := by
    intro n hn
    obtain ⟨a,ha,b,hb,rfl,hh⟩ := mem_balanceRound.mp hn
    refine mem_balanceRound.mpr ⟨a,ha,b,hb,rfl,?_⟩
    rcases hh with hh | hh | ⟨r, hr, h₁,h₂⟩ | ⟨e,he,f,hf,ha,hb,hw,hm⟩
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr (Or.inl ⟨r,hr,h h₁,h h₂⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e,he,f,hf,ha,hb,hw,h hm⟩))
  have hclosed : balanceRound vs es (balanceTable vs es) ⊆ balanceTable vs es := by
    have h := iterate_closed hmono ((pairs vs vs).map encode) (by
      intro R n hn
      obtain ⟨a,ha,b,hb,rfl,_⟩ := mem_balanceRound.mp hn
      exact List.mem_map_of_mem (mem_pairs.mpr ⟨ha,hb⟩))
    simpa [balanceTable] using h
  constructor
  · have hs (n : ℕ) (p q : V) : encode (p,q) ∈ (balanceRound vs es)^[n] [] → Balanced es p q := by
      induction n generalizing p q with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        intro h
        obtain ⟨a,_,b,_,hab,h⟩ := mem_balanceRound.mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (encode_injective hab)
        rcases h with rfl | h | ⟨r,_,h₁,h₂⟩ | ⟨e,he,f,hf,ha,hb,hw,hm⟩
        · exact .refl _
        · exact .zero h
        · exact .trans (ih _ _ h₁) (ih _ _ h₂)
        · have h₁ : (p, e.2.1, e.2.2) ∈ es := by simpa only [← ha, Prod.eta] using he
          have h₂ : (f.1, -e.2.1, q) ∈ es := by
            rw [← hb, (opposite_iff (hunit e he)).mp hw, neg_neg]
            exact hf
          exact .wrap h₁ (ih _ _ hm) h₂
    exact hs _ _ _
  · intro h
    induction h with
    | refl p => exact hclosed (mem_balanceRound.mpr ⟨p,hp,p,hq,rfl,Or.inl rfl⟩)
    | @zero p q ht => exact hclosed (mem_balanceRound.mpr ⟨p,hp,q,hq,rfl,Or.inr (Or.inl ht)⟩)
    | @trans p r q hl hr il ir =>
      have hmid' (x y : V) (h : Balanced es x y) : x ∈ vs → y ∈ vs := by
        induction h with
        | refl => exact id
        | zero h => exact fun _ => (he _ h).2
        | trans _ _ hi hj => exact hj ∘ hi
        | wrap _ _ h => exact fun _ => (he _ h).2
      have hm := hmid' p r hl hp
      exact hclosed (mem_balanceRound.mpr ⟨p,hp,q,hq,rfl,Or.inr (Or.inr
        (Or.inl ⟨r,hm,il hp hm,ir hm hq⟩))⟩)
    | @wrap p r s q w h₁ _ h₂ ih =>
      exact hclosed (mem_balanceRound.mpr ⟨p,hp,q,hq,rfl,Or.inr (Or.inr (Or.inr
        ⟨(p,w,r),h₁,(s,-w,q),h₂,rfl,rfl,(opposite_iff (hunit _ h₁)).mpr (neg_neg _).symm,
          ih (he _ h₁).2 (he _ h₂).1⟩))⟩)

-- An arc of magnitude n is replaced by n unit steps, with private intermediate vertices.
private abbrev Command (V : Type*) := V × Bool × ℕ × V
private abbrev Expanded (V : Type*) := V ⊕ (Command V × ℕ)

private def sign (b : Bool) : ℤ := if b then 1 else -1

private def weight {V : Type*} (e : Command V) : ℤ := sign e.2.1 * e.2.2.1

private def expandArc {V : Type*} (e : Command V) : List (Arc (Expanded V)) :=
  (.inl e.1, 0, .inr (e, e.2.2.1)) :: (.inr (e, 0), 0, .inl e.2.2.2) ::
    (List.range e.2.2.1).map (fun i => (.inr (e, i + 1), sign e.2.1, .inr (e, i)))

private def expand {V : Type*} (es : List (Command V)) : List (Arc (Expanded V)) :=
  es.flatMap expandArc

private def commandGraph {V : Type*} (es : List (Command V)) : LTS V (Command V) :=
  ⟨fun p e q => e ∈ es ∧ p = e.1 ∧ q = e.2.2.2⟩

private theorem mem_expand {V : Type*} {es : List (Command V)} {p q : Expanded V} {w : ℤ} :
    (p, w, q) ∈ expand es ↔ ∃ e ∈ es,
      (p = .inl e.1 ∧ w = 0 ∧ q = .inr (e, e.2.2.1)) ∨
      (p = .inr (e, 0) ∧ w = 0 ∧ q = .inl e.2.2.2) ∨
      ∃ i < e.2.2.1, p = .inr (e, i + 1) ∧ w = sign e.2.1 ∧ q = .inr (e, i) := by
  simp [expand, expandArc, List.mem_flatMap, List.mem_map, eq_comm, and_left_comm]

private theorem expand_unit {V : Type*} {es : List (Command V)} :
    ∀ e ∈ expand es, -1 ≤ e.2.1 ∧ e.2.1 ≤ 1 := by
  rintro ⟨p, w, q⟩ h
  obtain ⟨e, _, h | h | ⟨i, hi, h⟩⟩ := mem_expand.mp h
  · rcases h with ⟨_, rfl, _⟩
    change (-1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1
    decide
  · rcases h with ⟨_, rfl, _⟩
    change (-1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1
    decide
  · rcases h with ⟨_, rfl, _⟩
    cases e.2.1 <;> simp [sign]

private theorem expand_complete {V : Type*} {es : List (Command V)}
    {p q : V} {cs : List (Command V)} (h : (commandGraph es).MTr p cs q) :
    ∃ ws, (arcGraph (expand es)).MTr (.inl p) ws (.inl q) ∧ ws.sum = (cs.map weight).sum := by
  induction h with
  | refl => exact ⟨[], .refl, rfl⟩
  | @stepL p e r cs q he _ ih =>
    obtain ⟨he, rfl, rfl⟩ := he
    obtain ⟨ws, hws, hsum⟩ := ih
    have units (i : ℕ) (hi : i ≤ e.2.2.1) :
        (arcGraph (expand es)).MTr (.inr (e, i)) (List.replicate i (sign e.2.1)) (.inr (e, 0)) := by
      induction i with
      | zero => exact .refl
      | succ i ih =>
        exact .stepL (mem_expand.mpr ⟨e,he,Or.inr (Or.inr ⟨i,by omega,rfl,rfl,rfl⟩)⟩)
          (ih (by omega))
    have hstart : (arcGraph (expand es)).Tr (.inl e.1) 0 (.inr (e, e.2.2.1)) :=
      mem_expand.mpr ⟨e,he,Or.inl ⟨rfl,rfl,rfl⟩⟩
    have hdone : (arcGraph (expand es)).Tr (.inr (e, 0)) 0 (.inl e.2.2.2) :=
      mem_expand.mpr ⟨e,he,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
    refine ⟨(0 :: List.replicate e.2.2.1 (sign e.2.1) ++ [0]) ++ ws,
      (LTS.MTr.stepL hstart ((units _ le_rfl).stepR _ hdone)).comp _ hws, ?_⟩
    simp [List.sum_append, List.sum_replicate, hsum, weight, mul_comm]

private theorem expand_sound {V : Type*} {es : List (Command V)}
    {p q : V} {ws : List ℤ} (h : (arcGraph (expand es)).MTr (.inl p) ws (.inl q)) :
    ∃ cs, (commandGraph es).MTr p cs q ∧ (cs.map weight).sum = ws.sum := by
  let Inv (r : Expanded V) (n : ℤ) : Prop :=
    match r with
    | .inl r => ∃ cs, (commandGraph es).MTr p cs r ∧ (cs.map weight).sum = n
    | .inr (e, k) => ∃ cs, (commandGraph es).MTr p cs e.1 ∧
        (cs.map weight).sum + weight e - sign e.2.1 * k = n
  have stepInv {r s : Expanded V} {w n : ℤ} (he : (arcGraph (expand es)).Tr r w s)
      (hi : Inv r n) : Inv s (n + w) := by
    obtain ⟨e, hem, h | h | ⟨i, hi', h⟩⟩ := mem_expand.mp he
    · rcases h with ⟨rfl, rfl, rfl⟩
      obtain ⟨cs, hp, hsum⟩ := hi
      exact ⟨cs, hp, by simp [weight, hsum]⟩
    · rcases h with ⟨rfl, rfl, rfl⟩
      obtain ⟨cs, hp, hsum⟩ := hi
      exact ⟨cs ++ [e], hp.stepR _ ⟨hem,rfl,rfl⟩, by simpa [List.sum_append] using hsum⟩
    · rcases h with ⟨rfl, rfl, rfl⟩
      obtain ⟨cs, hp, hsum⟩ := hi
      refine ⟨cs, hp, ?_⟩
      change (cs.map weight).sum + weight e - sign e.2.1 * ((i + 1 : ℕ) : ℤ) = n at hsum
      rw [Int.natCast_succ, mul_add, mul_one] at hsum
      omega
  have invPath {r s : Expanded V} {zs : List ℤ} (hz : (arcGraph (expand es)).MTr r zs s)
      (n : ℤ) (hi : Inv r n) : Inv s (n + zs.sum) := by
    induction hz generalizing n with
    | refl => simpa using hi
    | stepL he _ ih => simpa [add_assoc] using ih _ (stepInv he hi)
  exact (show Inv (.inl q) ws.sum by
    simpa using invPath h 0 (show Inv (.inl p) 0 from ⟨[], .refl, rfl⟩))

/-! ## Detecting a disagreement -/

-- A mark remembers the letter at the selected position. Once selected, counting stops.
private def Tally (a : Option ℕ) (v : List ℕ) (b : Option ℕ) (i : ℕ) : Prop :=
  match a, b with
  | .none, .none => i = v.length
  | .none, .some b => v[i]? = some b
  | .some a, b => b = some a ∧ i = 0

private theorem tally_nil {a b : Option ℕ} {i : ℕ} :
    Tally a [] b i ↔ b = a ∧ i = 0 := by
  cases a <;> cases b <;> simp [Tally]

private theorem tally_append {a b : Option ℕ} {u v : List ℕ} {n : ℕ} :
    Tally a (u ++ v) b n ↔
      ∃ c i j, Tally a u c i ∧ Tally c v b j ∧ n = i + j := by
  cases a with
  | some a =>
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨some a, 0, 0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨c, i, j, hc, hj, rfl⟩
      obtain ⟨rfl,rfl⟩ : c = some a ∧ i = 0 := hc
      simpa [Tally] using hj
  | none =>
    cases b with
    | none =>
      constructor
      · intro h
        exact ⟨none, u.length, v.length, rfl, rfl, by simpa [Tally] using h⟩
      · rintro ⟨c, i, j, hi, hj, rfl⟩
        cases c with
        | none =>
          change i + j = (u ++ v).length
          rw [List.length_append, (show i = u.length from hi), (show j = v.length from hj)]
        | some c => simp [Tally] at hj
    | some b =>
      constructor
      · intro h
        change (u ++ v)[n]? = some b at h
        by_cases hn : n < u.length
        · rw [List.getElem?_append_left hn] at h
          exact ⟨some b, n, 0, h, ⟨rfl,rfl⟩, by simp⟩
        · rw [List.getElem?_append_right (by omega)] at h
          exact ⟨none, u.length, n - u.length, rfl, h, by omega⟩
      · rintro ⟨c, i, j, hi, hj, rfl⟩
        change (u ++ v)[i + j]? = some b
        cases c with
        | none =>
          have hi : i = u.length := hi
          subst i
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact hj
        | some c =>
          obtain ⟨hb, rfl⟩ : some b = some c ∧ j = 0 := hj
          have hget : u[i]? = some c := hi
          rw [Nat.add_zero, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hget).1, hget]
          exact hb.symm

private def choices (a : Option ℕ) (v : List ℕ) : List (Option ℕ × ℕ) :=
  if a.isSome then [(a, 0)]
  else (none, v.length) :: (List.range v.length).map (fun i => (v[i]?, i))

private theorem mem_choices {a b : Option ℕ} {v : List ℕ} {i : ℕ} :
    (b, i) ∈ choices a v ↔ Tally a v b i := by
  cases a with
  | some a => simp [choices, Tally]
  | none =>
    cases b with
    | none =>
      simp [choices, Tally, List.mem_map]
    | some b =>
      by_cases h : v[i]? = some b
      · have hi := (List.getElem?_eq_some_iff.mp h).1
        simp [choices, Tally, List.mem_map, hi]
      · simp [choices, Tally, List.mem_map, h]

private abbrev Marked := Cfg × Option ℕ × Option ℕ

private def blank (s : Cfg) : Marked := (s, none, none)

private def moves (t : Table) : List Move :=
  pairs [true, false] t.edges

private def stepB (t : Table) (s : Cfg) (m : Move) (s' : Cfg) : Bool :=
  decide (m.2 ∈ t.edges) && decide (s' ∈ cfgs t) &&
  decide (s.1.2 = [] ∨ s.2.2 = []) &&
  (if m.1 then decide (m.2.1 = s.1.1 ∧ s'.1.1 = m.2.2.2 ∧ s'.2.1 = s.2.1)
    else decide (m.2.1 = s.2.1 ∧ s'.2.1 = m.2.2.2 ∧ s'.1.1 = s.1.1)) &&
  decide ((s.1.2 ++ input (onSide true m)) ++ s'.2.2 =
    (s.2.2 ++ input (onSide false m)) ++ s'.1.2)

private theorem stepB_iff (t : Table) (s : Cfg) (m : Move) (s' : Cfg) :
    stepB t s m s' = true ↔ step t s m s' := by
  cases h : m.1 <;> simp [stepB, step, joined, h, and_assoc]

private abbrev ProductArc := Cfg × Move × Cfg

private def productArcs (t : Table) : List ProductArc :=
  ((pairs (cfgs t) (pairs (moves t) (cfgs t))).filter fun e => stepB t e.1 e.2.1 e.2.2)

private theorem mem_productArcs {t : Table} {s s' : Cfg} {m : Move} :
    (s, m, s') ∈ productArcs t ↔ s ∈ cfgs t ∧ step t s m s' := by
  rw [productArcs, List.mem_filter, mem_pairs, mem_pairs, stepB_iff]
  constructor
  · exact fun ⟨⟨hs, _, _⟩, he⟩ => ⟨hs, he⟩
  · intro ⟨hs, he⟩
    have hm : m ∈ moves t := by
      rcases m with ⟨b, e⟩
      cases b <;> simp [moves, he.1]
    exact ⟨⟨hs, hm, he.2.1⟩, he⟩

private def letters (t : Table) : List (Option ℕ) :=
  none :: (t.edges.flatMap fun e => e.2.1.2).map some

private def markedArcs (t : Table) : List (Command Marked) :=
  (productArcs t).flatMap fun (s, m, s') =>
    (pairs (letters t) (letters t)).flatMap fun (a, b) =>
      if m.1 then (choices a m.2.2.1.2).map fun (a', i) => ((s, a, b), true, i, (s', a', b))
      else (choices b m.2.2.1.2).map fun (b', i) => ((s, a, b), false, i, (s', a, b'))

private theorem mem_letters {t : Table} {w : List ℕ} {m : Move} {a : Option ℕ} {i : ℕ}
    (he : m.2 ∈ t.edges) (hw : w = m.2.2.1.2 ∨ w = [])
    (h : Tally none w a i) : a ∈ letters t := by
  cases a with
  | none => simp [letters]
  | some a =>
    have hm := List.mem_iff_getElem?.mpr ⟨i, show w[i]? = some a from h⟩
    simp only [letters, List.mem_cons, List.mem_map, List.mem_flatMap, Option.some.injEq,
      Option.some_ne_none, false_or]
    rcases hw with rfl | rfl
    · exact ⟨a, ⟨m.2, he, hm⟩, rfl⟩
    · simp at hm

private theorem mem_markedArcs {t : Table} {p q : Marked} {b : Bool} {i : ℕ} :
    (p, b, i, q) ∈ markedArcs t ↔
      ∃ m, (p.1, m, q.1) ∈ productArcs t ∧ p.2.1 ∈ letters t ∧ p.2.2 ∈ letters t ∧
        m.1 = b ∧
        Tally p.2.1 (output (onSide true m)) q.2.1 (if b then i else 0) ∧
        Tally p.2.2 (output (onSide false m)) q.2.2 (if b then 0 else i) := by
  rcases p with ⟨p,a,c⟩
  rcases q with ⟨q,a',c'⟩
  simp only [markedArcs, List.mem_flatMap]
  constructor
  · rintro ⟨⟨s, ⟨side, e⟩, s'⟩, hs, ⟨d,f⟩, hm, hh⟩
    obtain ⟨hd,hf⟩ := mem_pairs.mp hm
    cases side
    · change ( (p,a,c), b, i, (q,a',c')) ∈
        (choices f e.2.1.2).map (fun (c'', k) => ((s,d,f), false, k, (s',d,c''))) at hh
      obtain ⟨⟨c'',k⟩,hk,he⟩ := List.mem_map.mp hh
      simp only [Prod.mk.injEq] at he
      rcases he with ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
      exact ⟨(false,e), hs, hd,hf,rfl, by simp [output, onSide, edgesOnSide, tally_nil], by
        simpa [output, onSide, edgesOnSide] using mem_choices.mp hk⟩
    · change ( (p,a,c), b, i, (q,a',c')) ∈
        (choices d e.2.1.2).map (fun (a'', k) => ((s,d,f), true, k, (s',a'',f))) at hh
      obtain ⟨⟨a'',k⟩,hk,he⟩ := List.mem_map.mp hh
      simp only [Prod.mk.injEq] at he
      rcases he with ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
      exact ⟨(true,e), hs, hd,hf,rfl, by
        simpa [output, onSide, edgesOnSide] using mem_choices.mp hk, by
        simp [output, onSide, edgesOnSide, tally_nil]⟩
  · rintro ⟨⟨side,e⟩, hs, ha,hc,rfl, hl, hr⟩
    refine ⟨(p,(side,e),q),hs,(a,c),mem_pairs.mpr ⟨ha,hc⟩,?_⟩
    cases side
    · have h : a' = a := (tally_nil.mp hl).1
      subst a'
      exact List.mem_map.mpr ⟨(c',i),mem_choices.mpr (by
        simpa [output, onSide, edgesOnSide] using hr),rfl⟩
    · have h : c' = c := (tally_nil.mp hr).1
      subst c'
      exact List.mem_map.mpr ⟨(a',i),mem_choices.mpr (by
        simpa [output, onSide, edgesOnSide] using hl),rfl⟩

private theorem tally_out_letters {t : Table} {p q : Marked} {b : Bool} {i : ℕ}
    (h : (p, b, i, q) ∈ markedArcs t) :
    q.2.1 ∈ letters t ∧ q.2.2 ∈ letters t := by
  obtain ⟨m, hm, ha, hc, _, hl, hr⟩ := mem_markedArcs.mp h
  have he := (mem_productArcs.mp hm).2.1
  have hword (side) : output (onSide side m) = m.2.2.1.2 ∨ output (onSide side m) = [] := by
    by_cases h : m.1 = side <;> simp [onSide, edgesOnSide, output, h]
  constructor
  · cases hh : p.2.1 with
    | none => exact mem_letters he (hword _) (hh ▸ hl)
    | some a => exact (show q.2.1 = some a from (hh ▸ hl : Tally (some a) _ _ _).1) ▸ (hh ▸ ha)
  · cases hh : p.2.2 with
    | none => exact mem_letters he (hword _) (hh ▸ hr)
    | some a => exact (show q.2.2 = some a from (hh ▸ hr : Tally (some a) _ _ _).1) ▸ (hh ▸ hc)

private theorem marked_sound {t : Table} {p q : Marked} {cs : List (Command Marked)}
    (h : (commandGraph (markedArcs t)).MTr p cs q) :
    ∃ ms i j, (productGraph t).MTr p.1 ms q.1 ∧
      Tally p.2.1 (output (tape true ms)) q.2.1 i ∧
      Tally p.2.2 (output (tape false ms)) q.2.2 j ∧
      (cs.map weight).sum = (i : ℤ) - j := by
  induction h with
  | refl => exact ⟨[],0,0,.refl,tally_nil.mpr ⟨rfl,rfl⟩,tally_nil.mpr ⟨rfl,rfl⟩,rfl⟩
  | @stepL p e r cs q h₁ _ ih =>
    obtain ⟨he,rfl,rfl⟩ := h₁
    rcases e with ⟨p,b,n,r⟩
    obtain ⟨m,hm,_,_,hb,hl,hr⟩ := mem_markedArcs.mp he
    obtain ⟨ms,i,j,hpath,hi,hj,hs⟩ := ih
    refine ⟨m :: ms, (if b then n else 0) + i, (if b then 0 else n) + j,
      .stepL (mem_productArcs.mp hm).2 hpath, ?_, ?_, ?_⟩
    · rw [show tape true (m :: ms) = onSide true m ++ tape true ms by simp [tape, trace, onSide],
        output_append]
      exact tally_append.mpr ⟨_,_,_,hl,hi,rfl⟩
    · rw [show tape false (m :: ms) = onSide false m ++ tape false ms by simp [tape, trace, onSide],
        output_append]
      exact tally_append.mpr ⟨_,_,_,hr,hj,rfl⟩
    · cases b <;> simp [weight, sign, hs] <;> omega

private theorem marked_complete {t : Table} {s q : Cfg} {ms : List Move}
    (h : (productGraph t).MTr s ms q) (hs : s ∈ cfgs t)
    {a b c d : Option ℕ} {i j : ℕ} (ha : a ∈ letters t) (hb : b ∈ letters t)
    (hi : Tally a (output (tape true ms)) c i)
    (hj : Tally b (output (tape false ms)) d j) :
    ∃ cs, (commandGraph (markedArcs t)).MTr (s,a,b) cs (q,c,d) ∧
      (cs.map weight).sum = (i : ℤ) - j := by
  induction h generalizing a b c d i j with
  | refl =>
    obtain ⟨rfl,rfl⟩ := tally_nil.mp hi
    obtain ⟨rfl,rfl⟩ := tally_nil.mp hj
    exact ⟨[],.refl,rfl⟩
  | @stepL s m r ms q he hp ih =>
    have hmem := mem_productArcs.mpr ⟨hs,he⟩
    have prep (side : Bool) : tape side (m :: ms) = onSide side m ++ tape side ms := by
      simp [tape, trace, onSide]
    rw [prep, output_append] at hi hj
    obtain ⟨a',k,i',h₁,h₂,rfl⟩ := tally_append.mp hi
    obtain ⟨b',l,j',h₃,h₄,rfl⟩ := tally_append.mp hj
    let n := if m.1 then k else l
    have hn : (if m.1 then n else 0) = k ∧ (if m.1 then 0 else n) = l := by
      cases hside : m.1
      · have hz : k = 0 := (tally_nil.mp (by simpa [output,onSide,edgesOnSide,hside] using h₁)).2
        simp [n, hside, hz]
      · have hz : l = 0 := (tally_nil.mp (by simpa [output,onSide,edgesOnSide,hside] using h₃)).2
        simp [n, hside, hz]
    let e : Command Marked := ((s,a,b),m.1,n,(r,a',b'))
    have hem : e ∈ markedArcs t :=
      mem_markedArcs.mpr ⟨m,hmem,ha,hb,rfl,hn.1.symm ▸ h₁,hn.2.symm ▸ h₃⟩
    obtain ⟨cs,hcs,hcount⟩ :=
      ih he.2.1 (tally_out_letters hem).1 (tally_out_letters hem).2 h₂ h₄
    refine ⟨e :: cs,.stepL ⟨hem,rfl,rfl⟩ hcs,?_⟩
    change weight e + (cs.map weight).sum = _
    rw [hcount, ← hn.1, ← hn.2]
    cases hside : m.1 <;> simp [e, weight, sign, hside] <;> omega

private theorem start_mem_cfgs (t : Table) : start t ∈ cfgs t := by
  simp [mem_cfgs, start, names, suffixes]

private theorem path_mem_cfgs {t : Table} {p q : Cfg} {ms : List Move}
    (h : (productGraph t).MTr p ms q) (hp : p ∈ cfgs t) : q ∈ cfgs t := by
  induction h with
  | refl => exact hp
  | stepL he _ ih => exact ih he.2.1

private def plainArcs (t : Table) : List (Arc Cfg) :=
  (productArcs t).map fun e => (e.1, 0, e.2.2)

private theorem mem_plainArcs {t : Table} {p q : Cfg} {w : ℤ} :
    (p, w, q) ∈ plainArcs t ↔ w = 0 ∧ ∃ m, (p, m, q) ∈ productArcs t := by
  simp only [plainArcs, List.mem_map]
  constructor
  · rintro ⟨⟨s,m,r⟩,he,hh⟩
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl,rfl,rfl⟩ := hh
    exact ⟨rfl,m,he⟩
  · rintro ⟨rfl,m,hm⟩
    exact ⟨(p,m,q),hm,rfl⟩

private def plainTable (t : Table) : List ℕ := balanceTable (cfgs t) (plainArcs t)

private theorem mem_plainTable {t : Table} {p q : Cfg} (hp : p ∈ cfgs t) (hq : q ∈ cfgs t) :
    encode (p, q) ∈ plainTable t ↔ ∃ ms, (productGraph t).MTr p ms q := by
  have hvalid : ∀ e ∈ plainArcs t, e.1 ∈ cfgs t ∧ e.2.2 ∈ cfgs t := by
    rintro ⟨s,w,r⟩ h
    obtain ⟨_,m,hm⟩ := mem_plainArcs.mp h
    obtain ⟨hs,hr⟩ := mem_productArcs.mp hm
    exact ⟨hs,hr.2.1⟩
  have hunit : ∀ e ∈ plainArcs t, -1 ≤ e.2.1 ∧ e.2.1 ≤ 1 := by
    rintro ⟨s,w,r⟩ h
    obtain ⟨rfl,_⟩ := mem_plainArcs.mp h
    change (-1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1
    decide
  rw [plainTable, mem_balanceTable hp hq hvalid hunit]
  constructor
  · intro h
    obtain ⟨ws,hw,hzero⟩ := balanced_sound h
    clear h hzero hp hq
    induction hw with
    | refl => exact ⟨[],.refl⟩
    | stepL he _ ih =>
      obtain ⟨_,m,hm⟩ := mem_plainArcs.mp he
      obtain ⟨ms,hms⟩ := ih
      exact ⟨m :: ms,.stepL (mem_productArcs.mp hm).2 hms⟩
  · rintro ⟨ms,h⟩
    induction h with
    | refl => exact .refl _
    | stepL he _ ih =>
      have hm := mem_productArcs.mpr ⟨hp,he⟩
      exact .trans (.zero (mem_plainArcs.mpr ⟨rfl,_,hm⟩)) (ih he.2.1 hq)

private def goodB (t : Table) (k : ℕ) (m : Move) : Bool :=
  (decide (k = 0) && m.1 && decide (m.2.1 ∈ t.finalStates)) ||
  (decide (k = 1) && !m.1 && decide (m.2.1 ∈ t.finalStates)) ||
  (decide (k = 2) && m.1 && decide (m.2.2.1.1 ≠ [])) ||
  (decide (k = 3) && m.1 && decide (m.2.2.1.2 ≠ [])) ||
  (decide (k = 4) && !m.1 && decide (m.2.2.1.2 ≠ []))

private theorem goodB_iff (t : Table) (k : ℕ) (m : Move) :
    goodB t k m = true ↔ good t k m := by
  cases h : m.1 <;> simp [goodB, good, h, or_assoc]

private def visitsB (t : Table) (R : List ℕ) (p : Cfg) (k : ℕ) : Bool :=
  (productArcs t).any fun e =>
    goodB t k e.2.1 && memB R (encode (p, e.1)) && memB R (encode (e.2.2, p))

private def cycleB (t : Table) (R : List ℕ) (p : Cfg) : Bool :=
  (List.range 5).all (visitsB t R p)

private def liveB (t : Table) (s : Cfg) : Bool :=
  let R := plainTable t
  (cfgs t).any fun p => memB R (encode (s, p)) && cycleB t R p

private theorem liveB_iff {t : Table} {s : Cfg} (hs : s ∈ cfgs t) :
    liveB t s = true ↔
      ∃ p stem loop, (productGraph t).MTr s stem p ∧
        (productGraph t).MTr p loop p ∧ fair t loop := by
  simp only [liveB, cycleB, visitsB, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, memB_iff, goodB_iff, and_assoc]
  constructor
  · rintro ⟨p,hp,hsp,hgood⟩
    obtain ⟨stem,hstem⟩ := (mem_plainTable hs hp).mp hsp
    have build (n : ℕ) (hn : n ≤ 5) : ∃ loop, (productGraph t).MTr p loop p ∧
        ∀ k < n, ∃ m ∈ loop, good t k m := by
      induction n with
      | zero => exact ⟨[],.refl,fun k hk => (Nat.not_lt_zero k hk).elim⟩
      | succ n ih =>
        obtain ⟨loop,hl,hfl⟩ := ih (by omega)
        obtain ⟨⟨q,m,r⟩,he,hg,hpq,hrp⟩ := hgood n (by omega)
        obtain ⟨hq,hr⟩ := mem_productArcs.mp he
        obtain ⟨pre,hpre⟩ := (mem_plainTable hp hq).mp hpq
        obtain ⟨post,hpost⟩ := (mem_plainTable hr.2.1 hp).mp hrp
        refine ⟨loop ++ (pre ++ m :: post), hl.comp _ (hpre.comp _ (.stepL hr hpost)), ?_⟩
        intro k hk
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
        · obtain ⟨m,hm,hg⟩ := hfl k hk
          exact ⟨m,List.mem_append_left _ hm,hg⟩
        · exact ⟨m, by simp, hg⟩
    obtain ⟨loop,hloop,hf⟩ := build 5 le_rfl
    exact ⟨p,stem,loop,hstem,hloop,hf⟩
  · rintro ⟨p,stem,loop,ht,hl,hf⟩
    have hp := path_mem_cfgs ht hs
    refine ⟨p,hp,(mem_plainTable hs hp).mpr ⟨stem,ht⟩,?_⟩
    intro k hk
    obtain ⟨m,hm,hg⟩ := hf k hk
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem hm
    obtain ⟨q,hpre,hrest⟩ := hl.split
    obtain ⟨r,he,hpost⟩ := LTS.MTr.cons_iff.mp hrest
    have hq := path_mem_cfgs hpre hp
    exact ⟨(q,m,r),mem_productArcs.mpr ⟨hq,he⟩,hg,
      (mem_plainTable hp hq).mpr ⟨pre,hpre⟩,
      (mem_plainTable he.2.1 hp).mpr ⟨post,hpost⟩⟩

private def alphabet (t : Table) : List ℕ := t.edges.flatMap fun e => e.2.1.2

private def vertices (t : Table) : List Marked := pairs (cfgs t) (pairs (letters t) (letters t))

private def allVertices (t : Table) : List (Expanded Marked) :=
  let es := expand (markedArcs t)
  (vertices t).map Sum.inl ++ (es.map Prod.fst ++ es.map fun e => e.2.2)

private def markedTable (t : Table) : List ℕ :=
  balanceTable (allVertices t) (expand (markedArcs t))

private theorem markedTable_iff {t : Table} {s : Cfg} {a b : ℕ} (hs : s ∈ cfgs t)
    (ha : a ∈ alphabet t) (hb : b ∈ alphabet t) :
    encode ((Sum.inl (blank (start t)) : Expanded Marked),
      (Sum.inl (s, some a, some b) : Expanded Marked)) ∈ markedTable t ↔
      ∃ (ms : List Move) (k : ℕ), (productGraph t).MTr (start t) ms s ∧
        (output (tape true ms))[k]? = some a ∧ (output (tape false ms))[k]? = some b := by
  have hstart : Sum.inl (blank (start t)) ∈ allVertices t := by
    simp [allVertices, vertices, blank, start_mem_cfgs, letters]
  have hend : Sum.inl (s, some a, some b) ∈ allVertices t := by
    refine List.mem_append_left _ (List.mem_map_of_mem (mem_pairs.mpr ⟨hs, mem_pairs.mpr ⟨?_,?_⟩⟩))
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ha)
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hb)
  have hall : ∀ e ∈ expand (markedArcs t), e.1 ∈ allVertices t ∧ e.2.2 ∈ allVertices t := by
    intro e he
    exact ⟨List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem he)),
      List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem he))⟩
  rw [markedTable, mem_balanceTable hstart hend hall expand_unit]
  constructor
  · intro h
    obtain ⟨ws,hws,hzero⟩ := balanced_sound h
    obtain ⟨cs,hcs,hsum⟩ := expand_sound hws
    obtain ⟨ms,i,j,hpath,hi,hj,hsum'⟩ := marked_sound hcs
    have h : i = j := by omega
    subst j
    exact ⟨ms,i,hpath,hi,hj⟩
  · rintro ⟨ms,k,hms,hl,hr⟩
    obtain ⟨cs,hcs,hbal⟩ := marked_complete hms (start_mem_cfgs t)
      (a := none) (b := none) (c := some a) (d := some b) (i := k) (j := k)
      (by simp [letters]) (by simp [letters]) hl hr
    obtain ⟨ws,hws,hsum⟩ := expand_complete hcs
    exact balanced_complete expand_unit hws (by simp [hsum,hbal])

private theorem output_mem_alphabet {t : Table} {p q : Cfg} {ms : List Move} {a : ℕ}
    (h : (productGraph t).MTr p ms q) (side : Bool)
    (ha : a ∈ output (tape side ms)) : a ∈ alphabet t := by
  induction h with
  | refl => simp [output, tape, trace] at ha
  | @stepL p m r ms q he _ ih =>
    have hh : tape side (m :: ms) = onSide side m ++ tape side ms := by simp [tape, trace, onSide]
    rw [hh, output_append, List.mem_append] at ha
    rcases ha with ha | ha
    · by_cases hm : m.1 = side
      · exact List.mem_flatMap.mpr ⟨m.2,he.1,by simpa [output,onSide,edgesOnSide,hm] using ha⟩
      · simp [output,onSide,edgesOnSide,hm] at ha
    · exact ih ha

private def badB (t : Table) : Bool :=
  let R := markedTable t
  (cfgs t).any fun s => liveB t s && (alphabet t).any fun a => (alphabet t).any fun b =>
    decide (a ≠ b) &&
    memB R (encode ((Sum.inl (blank (start t)) : Expanded Marked),
      (Sum.inl (s, some a, some b) : Expanded Marked)))

private theorem badB_iff (t : Table) : badB t = true ↔ BadLasso t := by
  simp only [badB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, memB_iff]
  constructor
  · rintro ⟨s,hs,hlive,a,ha,b,hb,hne,hreach⟩
    obtain ⟨pre,k,hpre,hleft,hright⟩ := (markedTable_iff hs ha hb).mp hreach
    obtain ⟨p,stem,loop,hstem,hloop,hfair⟩ := (liveB_iff hs).mp hlive
    exact ⟨s,p,pre,stem,loop,hpre,⟨k,a,b,hleft,hright,hne⟩,hstem,hloop,hfair⟩
  · rintro ⟨s,p,pre,stem,loop,hpre,⟨k,a,b,hleft,hright,hne⟩,hstem,hloop,hfair⟩
    have hs := path_mem_cfgs hpre (start_mem_cfgs t)
    have ha := output_mem_alphabet hpre true (List.mem_iff_getElem?.mpr ⟨k,hleft⟩)
    have hb := output_mem_alphabet hpre false (List.mem_iff_getElem?.mpr ⟨k,hright⟩)
    exact ⟨s,hs,(liveB_iff hs).mpr ⟨p,stem,loop,hstem,hloop,hfair⟩,a,ha,b,hb,hne,
      (markedTable_iff hs ha hb).mpr ⟨pre,k,hpre,hleft,hright⟩⟩

/-! ## Primitive recursiveness of the test -/

section Computable

private theorem primrec_pairs {α β : Type*} [Primcodable α] [Primcodable β] :
    Primrec₂ (pairs (α := α) (β := β)) :=
  (Primrec.list_flatMap Primrec.fst
    (Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂

private theorem primrec_ifBool {α β : Type*} [Primcodable α] [Primcodable β]
    {b : α → Bool} {l r : α → β} (hb : Primrec b) (hl : Primrec l) (hr : Primrec r) :
    Primrec fun p => if b p then l p else r p :=
  (Primrec.cond hb hl hr).of_eq fun p => by cases b p <;> rfl

private theorem primrec_mem {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} {l : α → List β} {d : ∀ a, Decidable (f a ∈ l a)}
    (hf : Primrec f) (hl : Primrec l) :
    Primrec fun a => @decide (f a ∈ l a) (d a) := by
  let _ := Encodable.decidableEqOfEncodable β
  refine (primrec_list_any ((Primrec.eq.decide.comp (hf.comp Primrec.fst) Primrec.snd).to₂)
    hl).of_eq fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨b, hb, he⟩ => he.symm ▸ hb, fun h => ⟨f a, h, rfl⟩⟩

private theorem primrec_opposite : Primrec₂ fun w v => decide (opposite w v) := by
  have check (i j : ℤ) : Primrec fun p : ℤ × ℤ => decide (p.1 = i) && decide (p.2 = j) :=
    Primrec.and.comp (Primrec.eq.decide.comp Primrec.fst (Primrec.const i))
      (Primrec.eq.decide.comp Primrec.snd (Primrec.const j))
  exact (Primrec.or.comp (check 0 0) (Primrec.or.comp (check 1 (-1)) (check (-1) 1))).to₂

private theorem primrec_roundB {V : Type*} [Primcodable V] [DecidableEq V] :
    Primrec fun d : (List V × List (Arc V) × List ℕ) × (V × V) =>
      roundB d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2 := by
  let D := (List V × List (Arc V) × List ℕ) × (V × V)
  have vs : Primrec fun d : D => d.1.1 := Primrec.fst.comp Primrec.fst
  have es : Primrec fun d : D => d.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have rs : Primrec fun d : D => d.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have p : Primrec fun d : D => d.2.1 := Primrec.fst.comp Primrec.snd
  have q : Primrec fun d : D => d.2.2 := Primrec.snd.comp Primrec.snd
  have concat : Primrec fun d : D => d.1.1.any fun r =>
      memB d.1.2.2 (encode (d.2.1, r)) && memB d.1.2.2 (encode (r, d.2.2)) :=
    primrec_list_any (Primrec.and.comp
      (primrec_memB.comp (rs.comp Primrec.fst)
        (Primrec.encode.comp (Primrec.pair (p.comp Primrec.fst) Primrec.snd)))
      (primrec_memB.comp (rs.comp Primrec.fst)
        (Primrec.encode.comp (Primrec.pair Primrec.snd (q.comp Primrec.fst))))).to₂ vs
  have wrap : Primrec fun d : D => d.1.2.1.any fun e => d.1.2.1.any fun f =>
      decide (e.1 = d.2.1) && decide (f.2.2 = d.2.2) &&
      decide (opposite e.2.1 f.2.1) && memB d.1.2.2 (encode (e.2.2, f.1)) := by
    apply primrec_list_any _ es
    change Primrec _
    apply primrec_list_any _ (es.comp Primrec.fst)
    change Primrec _
    let X := (D × Arc V) × Arc V
    have hd : Primrec fun x : X => x.1.1 := Primrec.fst.comp Primrec.fst
    have he : Primrec fun x : X => x.1.2 := Primrec.snd.comp Primrec.fst
    have hf : Primrec fun x : X => x.2 := Primrec.snd
    have heSrc := Primrec.fst.comp he
    have hfDst := Primrec.snd.comp (Primrec.snd.comp hf)
    have heDst := Primrec.snd.comp (Primrec.snd.comp he)
    have hfSrc := Primrec.fst.comp hf
    have heW := Primrec.fst.comp (Primrec.snd.comp he)
    have hfW := Primrec.fst.comp (Primrec.snd.comp hf)
    exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.decide.comp heSrc (p.comp hd))
      (Primrec.eq.decide.comp hfDst (q.comp hd)))
      (primrec_opposite.comp heW hfW))
      (primrec_memB.comp (rs.comp hd) (Primrec.encode.comp (Primrec.pair heDst hfSrc)))
  exact Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.eq.decide.comp p q)
    (primrec_mem (Primrec.pair p (Primrec.pair (Primrec.const 0) q)) es)) concat) wrap

private theorem primrec_balanceTable {V : Type*} [Primcodable V] :
    Primrec₂ (balanceTable (V := V)) := by
  let _ := Encodable.decidableEqOfEncodable V
  have ep : Primrec fun d : List V × List (Arc V) => pairs d.1 d.1 :=
    primrec_pairs.comp Primrec.fst Primrec.fst
  have hround : Primrec₂ fun (d : List V × List (Arc V)) r => balanceRound d.1 d.2 r := by
    change Primrec _
    apply Primrec.listFilterMap (ep.comp Primrec.fst)
    change Primrec _
    let X := ((List V × List (Arc V)) × List ℕ) × (V × V)
    have hvs : Primrec fun x : X => x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hes : Primrec fun x : X => x.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hrs : Primrec fun x : X => x.1.2 := Primrec.snd.comp Primrec.fst
    have test := primrec_roundB.comp
      (Primrec.pair (Primrec.pair hvs (Primrec.pair hes hrs)) Primrec.snd)
    exact primrec_ifBool test (Primrec.option_some.comp (Primrec.encode.comp Primrec.snd))
      (Primrec.const none)
  exact (Primrec.nat_iterate (Primrec.list_length.comp ep) (Primrec.const []) hround).to₂

private theorem primrec_data : Primrec fun t : Table => (t.initial, t.finalStates, t.edges) :=
  Primrec.of_equiv (e :=
    { toFun := fun t : Table => (t.initial, t.finalStates, t.edges)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

private theorem primrec_initial : Primrec fun t : Table => t.initial :=
  Primrec.fst.comp primrec_data

private theorem primrec_finals : Primrec fun t : Table => t.finalStates :=
  (Primrec.fst.comp Primrec.snd).comp primrec_data

private theorem primrec_edges : Primrec fun t : Table => t.edges :=
  (Primrec.snd.comp Primrec.snd).comp primrec_data

private theorem primrec_inputWord : Primrec fun e : Edge => e.2.1.1 :=
  Primrec.fst.comp (Primrec.fst.comp Primrec.snd)

private theorem primrec_outputWord : Primrec fun e : Edge => e.2.1.2 :=
  Primrec.snd.comp (Primrec.fst.comp Primrec.snd)

private theorem primrec_names : Primrec names :=
  Primrec.list_cons.comp primrec_initial
    (Primrec.list_append.comp (Primrec.list_append.comp primrec_finals
      (Primrec.list_map primrec_edges (Primrec.fst.comp Primrec.snd).to₂))
      (Primrec.list_map primrec_edges (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).to₂))

private theorem primrec_suffixes : Primrec suffixes :=
  Primrec.list_cons.comp (Primrec.const [])
    (Primrec.list_flatMap primrec_edges
      ((Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp
        (Primrec.list_length.comp primrec_inputWord)))
        (Primrec.list_drop.comp Primrec.snd (primrec_inputWord.comp Primrec.fst)).to₂).comp
        Primrec.snd).to₂)

private theorem primrec_cfgs : Primrec cfgs :=
  let h := primrec_pairs.comp primrec_names primrec_suffixes
  primrec_pairs.comp h h

private theorem primrec_moves : Primrec moves :=
  primrec_pairs.comp (Primrec.const _) primrec_edges

private theorem primrec_onInput (side : Bool) : Primrec fun m => input (onSide side m) := by
  refine (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const side))
    (primrec_inputWord.comp Primrec.snd) (Primrec.const [])).of_eq fun m => ?_
  by_cases h : m.1 = side <;> simp [input, onSide, edgesOnSide, h]

private theorem primrec_stepB : Primrec fun p : Table × ProductArc =>
    stepB p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  let X := Table × ProductArc
  have ht : Primrec fun p : X => p.1 := Primrec.fst
  have hs : Primrec fun p : X => p.2.1 := Primrec.fst.comp Primrec.snd
  have hm : Primrec fun p : X => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq : Primrec fun p : X => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have he := Primrec.snd.comp hm
  have hsrc := Primrec.fst.comp he
  have hdst := Primrec.snd.comp (Primrec.snd.comp he)
  have hsl := Primrec.fst.comp (Primrec.fst.comp hs)
  have hsr := Primrec.fst.comp (Primrec.snd.comp hs)
  have hql := Primrec.fst.comp (Primrec.fst.comp hq)
  have hqr := Primrec.fst.comp (Primrec.snd.comp hq)
  have hrl := Primrec.snd.comp (Primrec.fst.comp hs)
  have hrr := Primrec.snd.comp (Primrec.snd.comp hs)
  have eft := Primrec.snd.comp (Primrec.fst.comp hq)
  have ert := Primrec.snd.comp (Primrec.snd.comp hq)
  have hl := (Primrec.eq.comp hsrc hsl).and
    ((Primrec.eq.comp hql hdst).and (Primrec.eq.comp hqr hsr))
  have hr := (Primrec.eq.comp hsrc hsr).and
    ((Primrec.eq.comp hqr hdst).and (Primrec.eq.comp hql hsl))
  have hand := (Primrec.eq.comp hrl (Primrec.const [])).or (Primrec.eq.comp hrr (Primrec.const []))
  have hjoin := Primrec.eq.decide.comp
    (Primrec.list_append.comp (Primrec.list_append.comp hrl ((primrec_onInput true).comp hm)) ert)
    (Primrec.list_append.comp (Primrec.list_append.comp hrr ((primrec_onInput false).comp hm)) eft)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (primrec_mem he (primrec_edges.comp ht))
      (primrec_mem hq (primrec_cfgs.comp ht)))
    hand.decide) (primrec_ifBool (Primrec.fst.comp hm) hl.decide hr.decide)) hjoin

private theorem primrec_productArcs : Primrec productArcs :=
  primrec_list_filter primrec_stepB.to₂
    (primrec_pairs.comp primrec_cfgs (primrec_pairs.comp primrec_moves primrec_cfgs))

private theorem primrec_alphabet : Primrec alphabet :=
  Primrec.list_flatMap primrec_edges (primrec_outputWord.comp Primrec.snd).to₂

private theorem primrec_letters : Primrec letters :=
  Primrec.list_cons.comp (Primrec.const none)
    (Primrec.list_map primrec_alphabet (Primrec.option_some.comp Primrec.snd).to₂)

private theorem primrec_choices : Primrec₂ choices := by
  have len : Primrec fun p : Option ℕ × List ℕ => p.2.length :=
    Primrec.list_length.comp Primrec.snd
  exact (primrec_ifBool (Primrec.option_isSome.comp Primrec.fst)
    (Primrec.list_cons.comp (Primrec.pair Primrec.fst (Primrec.const 0)) (Primrec.const []))
    (Primrec.list_cons.comp (Primrec.pair (Primrec.const none) len)
      (Primrec.list_map (Primrec.list_range.comp len)
        (Primrec.pair (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          Primrec.snd).to₂))).to₂

private theorem primrec_markedArcs : Primrec markedArcs := by
  apply Primrec.list_flatMap primrec_productArcs
  change Primrec _
  apply Primrec.list_flatMap ((primrec_pairs.comp primrec_letters primrec_letters).comp Primrec.fst)
  change Primrec _
  let X := (Table × ProductArc) × (Option ℕ × Option ℕ)
  have e : Primrec fun p : X => p.1.2 := Primrec.snd.comp Primrec.fst
  have s := Primrec.fst.comp e
  have q := Primrec.snd.comp (Primrec.snd.comp e)
  have m := Primrec.fst.comp (Primrec.snd.comp e)
  have w := primrec_outputWord.comp (Primrec.snd.comp m)
  have a : Primrec fun p : X => p.2.1 := Primrec.fst.comp Primrec.snd
  have b : Primrec fun p : X => p.2.2 := Primrec.snd.comp Primrec.snd
  have pair := Primrec.pair s (Primrec.pair a b)
  refine primrec_ifBool (Primrec.fst.comp m) ?_ ?_
  · apply Primrec.list_map (primrec_choices.comp a w)
    change Primrec _
    exact Primrec.pair (pair.comp Primrec.fst) (Primrec.pair (Primrec.const true)
      (Primrec.pair (Primrec.snd.comp Primrec.snd)
        (Primrec.pair (q.comp Primrec.fst)
          (Primrec.pair (Primrec.fst.comp Primrec.snd) (b.comp Primrec.fst)))))
  · apply Primrec.list_map (primrec_choices.comp b w)
    change Primrec _
    exact Primrec.pair (pair.comp Primrec.fst) (Primrec.pair (Primrec.const false)
      (Primrec.pair (Primrec.snd.comp Primrec.snd)
        (Primrec.pair (q.comp Primrec.fst)
          (Primrec.pair (a.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))))

private theorem primrec_expandArc {V : Type*} [Primcodable V] :
    Primrec (expandArc (V := V)) := by
  have n : Primrec fun e : Command V => e.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have dst : Primrec fun e : Command V => e.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have start : Primrec fun e : Command V => ((Sum.inl e.1 : Expanded V), (0 : ℤ),
      (Sum.inr (e, e.2.2.1) : Expanded V)) :=
    Primrec.pair (Primrec.sumInl.comp Primrec.fst) (Primrec.pair (Primrec.const 0)
      (Primrec.sumInr.comp (Primrec.pair Primrec.id n)))
  have stop : Primrec fun e : Command V => ((Sum.inr (e, 0) : Expanded V), (0 : ℤ),
      (Sum.inl e.2.2.2 : Expanded V)) :=
    Primrec.pair (Primrec.sumInr.comp (Primrec.pair Primrec.id (Primrec.const 0)))
      (Primrec.pair (Primrec.const 0) (Primrec.sumInl.comp dst))
  have hs : Primrec sign :=
    primrec_ifBool Primrec.id (Primrec.const 1) (Primrec.const (-1))
  exact Primrec.list_cons.comp start (Primrec.list_cons.comp stop
    (Primrec.list_map (Primrec.list_range.comp n)
      (Primrec.pair (Primrec.sumInr.comp (Primrec.pair Primrec.fst (Primrec.succ.comp Primrec.snd)))
        (Primrec.pair (hs.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.sumInr.comp Primrec.id))).to₂))

private theorem primrec_expanded : Primrec fun t => expand (markedArcs t) :=
  Primrec.list_flatMap primrec_markedArcs (primrec_expandArc.comp Primrec.snd).to₂

private theorem primrec_markedTable : Primrec markedTable := by
  have hv : Primrec vertices :=
    primrec_pairs.comp primrec_cfgs (primrec_pairs.comp primrec_letters primrec_letters)
  have hv' : Primrec allVertices :=
    Primrec.list_append.comp (Primrec.list_map hv (Primrec.sumInl.comp Primrec.snd).to₂)
      (Primrec.list_append.comp
        (Primrec.list_map primrec_expanded (Primrec.fst.comp Primrec.snd).to₂)
        (Primrec.list_map primrec_expanded (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).to₂))
  exact primrec_balanceTable.comp hv' primrec_expanded

private theorem primrec_plainTable : Primrec plainTable :=
  primrec_balanceTable.comp primrec_cfgs
    (Primrec.list_map primrec_productArcs
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair (Primrec.const 0)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂)

private theorem primrec_goodB : Primrec fun d : Table × ℕ × Move =>
    goodB d.1 d.2.1 d.2.2 := by
  let X := Table × ℕ × Move
  have t : Primrec fun d : X => d.1 := Primrec.fst
  have k : Primrec fun d : X => d.2.1 := Primrec.fst.comp Primrec.snd
  have m : Primrec fun d : X => d.2.2 := Primrec.snd.comp Primrec.snd
  have e := Primrec.snd.comp m
  have final : Primrec fun d : X => decide (d.2.2.2.1 ∈ d.1.finalStates) :=
    primrec_mem (Primrec.fst.comp e) (primrec_finals.comp t)
  have side := Primrec.fst.comp m
  have kEq (i : ℕ) := Primrec.eq.decide.comp k (Primrec.const i)
  have nonempty {f : X → List ℕ} (hf : Primrec f) : Primrec fun d => decide (f d ≠ []) :=
    (Primrec.eq.comp hf (Primrec.const [])).not.decide
  exact Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
    (Primrec.and.comp (Primrec.and.comp (kEq 0) side) final)
    (Primrec.and.comp (Primrec.and.comp (kEq 1) (Primrec.not.comp side)) final))
    (Primrec.and.comp (Primrec.and.comp (kEq 2) side) (nonempty (primrec_inputWord.comp e))))
    (Primrec.and.comp (Primrec.and.comp (kEq 3) side) (nonempty (primrec_outputWord.comp e))))
    (Primrec.and.comp (Primrec.and.comp (kEq 4) (Primrec.not.comp side))
      (nonempty (primrec_outputWord.comp e)))

private theorem primrec_visitsB :
    Primrec₂ fun (x : Table × List ℕ × Cfg) k => visitsB x.1 x.2.1 x.2.2 k := by
  let X := (Table × List ℕ × Cfg) × ℕ
  let Y := X × ProductArc
  have t : Primrec fun x : X => x.1.1 := Primrec.fst.comp Primrec.fst
  have x : Primrec fun y : Y => y.1.1 := Primrec.fst.comp Primrec.fst
  have k : Primrec fun y : Y => y.1.2 := Primrec.snd.comp Primrec.fst
  have e : Primrec fun y : Y => y.2 := Primrec.snd
  have m := Primrec.fst.comp (Primrec.snd.comp e)
  have q := Primrec.fst.comp e
  have r := Primrec.snd.comp (Primrec.snd.comp e)
  have p := Primrec.snd.comp (Primrec.snd.comp x)
  have reach := Primrec.fst.comp (Primrec.snd.comp x)
  have check {f g : Y → Cfg} (hf : Primrec f) (hg : Primrec g) :=
    primrec_memB.comp reach (Primrec.encode.comp (Primrec.pair hf hg))
  have hedges := Primrec.and.comp (Primrec.and.comp
    (primrec_goodB.comp (Primrec.pair (t.comp Primrec.fst) (Primrec.pair k m)))
    (check p q)) (check r p)
  exact (primrec_list_any hedges.to₂ (primrec_productArcs.comp t)).to₂

private theorem primrec_cycleB :
    Primrec fun x : Table × List ℕ × Cfg => cycleB x.1 x.2.1 x.2.2 :=
  primrec_list_all primrec_visitsB (Primrec.const (List.range 5))

private theorem primrec_liveB : Primrec₂ liveB := by
  let X := (Table × Cfg) × Cfg
  have t : Primrec fun x : X => x.1.1 := Primrec.fst.comp Primrec.fst
  have s : Primrec fun x : X => x.1.2 := Primrec.snd.comp Primrec.fst
  have p : Primrec fun x : X => x.2 := Primrec.snd
  have reach := primrec_plainTable.comp t
  have check :=
    Primrec.and.comp (primrec_memB.comp reach (Primrec.encode.comp (Primrec.pair s p)))
      (primrec_cycleB.comp (Primrec.pair t (Primrec.pair reach p)))
  exact (primrec_list_any check.to₂ (primrec_cfgs.comp Primrec.fst)).to₂

private theorem primrec_start : Primrec start :=
  let h := Primrec.pair primrec_initial (Primrec.const ([] : List ℕ))
  Primrec.pair h h

private theorem primrec_badB : Primrec badB := by
  unfold badB
  dsimp only
  apply primrec_list_any _ primrec_cfgs
  change Primrec _
  apply Primrec.and.comp primrec_liveB
  apply primrec_list_any _ (primrec_alphabet.comp Primrec.fst)
  change Primrec _
  apply primrec_list_any _ (primrec_alphabet.comp (Primrec.fst.comp Primrec.fst))
  change Primrec _
  let X := ((Table × Cfg) × ℕ) × ℕ
  have u : Primrec fun x : X => x.1.1 := Primrec.fst.comp Primrec.fst
  have t := Primrec.fst.comp u
  have s := Primrec.snd.comp u
  have a : Primrec fun x : X => x.1.2 := Primrec.snd.comp Primrec.fst
  have b : Primrec fun x : X => x.2 := Primrec.snd
  have start : Primrec fun x : X => (Sum.inl (blank (start x.1.1.1)) : Expanded Marked) :=
    Primrec.sumInl.comp (Primrec.pair (primrec_start.comp t) (Primrec.const (none, none)))
  have target : Primrec fun x : X => (Sum.inl (x.1.1.2, some x.1.2, some x.2) : Expanded Marked) :=
    Primrec.sumInl.comp (Primrec.pair s
      (Primrec.pair (Primrec.option_some.comp a) (Primrec.option_some.comp b)))
  exact Primrec.and.comp (Primrec.eq.comp a b).not.decide
    (primrec_memB.comp (primrec_markedTable.comp t)
      (Primrec.encode.comp (Primrec.pair start target)))

end Computable

/-- Gire's functionality theorem: a machine decides from a finite table whether the transducer
is functional, that is, whether no input has two distinct outputs.

Source: F. Gire, "Two decidability problems for infinite words", *Information Processing
Letters* 22(3) (1986), 135–140; restated as Theorem 4.3 in Finkel (2012). -/
public theorem tm2Decidable_functional :
    Decidability.TM2Decidable (fun t : BuchiTransducer ℕ ℕ => t.Functional) := by
  classical
  apply tm2Decidable_iff_computablePred.mpr
  refine computablePred_of_primrec_bool (Primrec.not.comp primrec_badB) fun t => ?_
  rw [Bool.not_eq_true', ← Bool.not_eq_true, badB_iff]
  exact ⟨fun h => by_contradiction (fun hn => h (badLasso_of_not_functional hn)),
    fun h hbad => not_functional_of_badLasso hbad h⟩

end Cslib.Automata.BuchiTransducer
