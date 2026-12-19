/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeFromSpace
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Compiling bounded work space into layered bit queries

Every input of a fixed length uses the *same* work-tape windows. A control label, head positions,
window contents and one output bit determine a program node. On an interior input cell the node
queries the bit at that position. At a boundary (or after halting) the answer is immaterial.
Each layer simulates a single transition. The machine's output port is never read.
-/

@[expose] public section

namespace Cslib.Complexity.SpaceBranching

open _root_.Turing

/-- **Layered deterministic bit-query program.**
For $n$ input bits and a finite set of width states, the starting state is fixed. Each table
is a query layer: a state specifies a bit index and two successor states, one for each answer.
Both outgoing edges lead to the next layer, so paths cannot cycle. A final Boolean lookup
identifies the last-layer states with the two verdict exits. Indices may be queried repeatedly.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §13.4.4, Theorem 13.15, p. 248,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For $S(n)\ge\log n$ and a language in deterministic space $S(n)$, the text bounds the size of
a branching program by $c^{S(n)}$ for some $c>1$. The finite model with one common width,
adaptive bit queries and two final exits is defined here. -/
structure QueryLayers (n : ℕ) (W : Type*) [Fintype W] where
  start : W
  layers : List (W → Fin n × (Bool → W))
  exit : W → Bool

/-- **Evaluation of a layered query program.**
Given a length-$n$ bit assignment and a deterministic program on a finite width set, start
at its prescribed state and follow one selected edge in each table. The bit read is indexed
by the current node, and the final state's exit gives the answer; an empty table list makes
no queries.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §13.4.4, Theorem 13.15, p. 248,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For $S(n)\ge\log n$ and a language in deterministic space $S(n)$, the text bounds the size of
a branching program by $c^{S(n)}$ for some $c>1$. The evaluator for this list of deterministic
layers, including zero layers, is defined here. -/
def QueryLayers.eval {n W} [Fintype W] (P : QueryLayers n W) (x : Fin n → Bool) : Bool :=
  P.exit (P.layers.foldl (fun w table => (table w).2 (x (table w).1)) P.start)

variable {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)

private abbrev Mem (Q : Type) (k s : ℕ) := BoundedStorage Bool Q (fun _ : Fin k => s)
private abbrev Node (Q : Type) (k n s : ℕ) := Fin (n + 2) × Mem Q k s × Bool
private abbrev lastBit (l : List Bool) := l.getLast?.getD false

private def pack {w : List Bool} (s : ℕ) (c : Cfg k Bool Q w) : Node Q k w.length s :=
  (c.inputPos, c.storage.toBounded (fun _ => s), lastBit c.output)

private def expand {s : ℕ} (m : Mem Q k s) : Storage Bool Q k :=
  ⟨m.1, fun i z => if hz : z ∈ window s then m.2.1 i ⟨z, hz⟩ else none,
    fun i => (m.2.2 i).val⟩

private theorem expand_pack {s : ℕ} (a : Storage Bool Q k) (h : a.FitsIn (fun _ => s)) :
    expand (a.toBounded (fun _ => s)) = a := by
  apply Storage.ext
  · rfl
  · funext i z
    by_cases hz : z ∈ window s
    · simp [expand, Storage.toBounded, hz]
    · have blank : a.workTapes i z = none := by
        by_contra ne; exact hz (mem_window.mpr (h.cell_le i z ne))
      simp [expand, Storage.toBounded, hz, blank]
  · funext i
    simp [expand, Storage.toBounded, mem_window.mpr (h.pos_le i)]

private theorem fits {w : List Bool} {s : ℕ} (space : M.RunsInSpace w s) (u : ℕ) :
    (M.runFrom (M.initCfg w) u).storage.FitsIn (fun _ => s) := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic M w u
  apply Storage.FitsIn_mono (x := p.last.storage) (a := p.spaceUsedByTape) _ p.storage_fitsIn
  intro j
  exact (Finset.single_le_sum (s := Finset.univ) (f := p.spaceUsedByTape)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ j)).trans (space p)

private def address {n : ℕ} (hn : 0 < n) (p : Fin (n + 2)) : Fin n :=
  if h : p.val - 1 < n then ⟨p.val - 1, h⟩ else ⟨0, hn⟩
private def scanned {n} (p : Fin (n + 2)) (bit : Bool) : Option Bool :=
  if p.val = 0 ∨ p.val = n + 1 then none else some bit

private theorem scanned_eq {w : List Bool} (hw : 0 < w.length) (c : Cfg k Bool Q w) :
    scanned c.inputPos (w.get (address hw c.inputPos)) = c.inputSymbol := by
  by_cases bd : c.inputPos.val = 0 ∨ c.inputPos.val = w.length + 1
  · rw [scanned, ite_eq_left bd, inputSymbol_eq_none_of_boundary bd]
  · have hp := c.inputPos.isLt
    have h : c.inputPos.val - 1 < w.length := by omega
    rw [inputSymbolInner (c.inputPos.val - 1) (by omega) h]
    rw [scanned, ite_eq_right bd]; simp [address, h]

private noncomputable def advance {s n} (v : Node Q k n s) (bit : Bool) : Node Q k n s :=
  let m := expand v.2.1
  match m.state with
  | none => v
  | some q =>
    let a := M.tr q (scanned v.1 bit) (fun j => m.workTapes j (m.workTapePos j))
    let stub : Cfg k Bool Q [] := ⟨m.state, 1, m.workTapes, m.workTapePos, []⟩
    (moveInputPos v.1 a.inputTape, (a.apply stub).storage.toBounded (fun _ => s),
      a.output.getD v.2.2)

private theorem advance_pack {s} {w : List Bool} (hw : 0 < w.length) (c : Cfg k Bool Q w)
    (h : c.storage.FitsIn (fun _ => s)) :
    advance M (pack s c) (w.get (address hw c.inputPos)) = pack s (M.step c) := by
  simp only [advance, pack, expand_pack _ h, scanned_eq hw c]
  cases hc : c.state with
  | none => simp [Cfg.storage, hc]
  | some q =>
    rw [MultiTapeTM.step_of_state hc]
    simp only [Cfg.storage, hc]
    congr 1
    apply Prod.ext
    · rfl
    let a := (M.tr q c.inputSymbol c.workTapeSymbols).output
    change a.getD (lastBit c.output) = lastBit (c.output ++ a.toList)
    cases a <;> simp [lastBit, List.getLast?_append]

private def startNode (n s : ℕ) : Node Q k n s :=
  (1, (Storage.mk (some M.q₀) (fun _ _ => none) (fun _ => 0)).toBounded (fun _ => s), false)
private noncomputable def table {n} (hn : 0 < n) (s : ℕ) (v : Node Q k n s) :
    Fin n × (Bool → Node Q k n s) := (address hn v.1, advance M v)

variable [Fintype Q]

/-- **Finite-window program for a positive input length.**
For a fixed deterministic binary machine with finite control and $k$ work tapes, choose a word
length $n>0$, a common work radius $s$ and a clock $T$. The resulting $T$ query layers store
input-head position, control, all work heads and symbols in $[-s,s]$, and the last emitted bit
(default false). An interior position queries its input bit; at either boundary the branch ignores
the answer. Only the proof of correctness requires the machine to stay within these windows.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §13.4.4, Theorem 13.15, p. 248,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For $S(n)\ge\log n$ and a language in deterministic space $S(n)$, the text bounds the size of
a branching program by $c^{S(n)}$ for some $c>1$. The fixed-radius windows, stored output bit
and explicit time-unrolling construction are given here. -/
@[no_expose] noncomputable def spaceQueryProgram {n} (hn : 0 < n) (s T : ℕ) :
    QueryLayers n (Fin (n + 2) × BoundedStorage Bool Q (fun _ : Fin k => s) × Bool) :=
  ⟨startNode M n s, List.replicate T (table M hn s), fun v => v.2.2⟩

/-- **Correctness of all layers on a space-bounded run.**
For a nonempty bit word on the read-only input of a finite-control deterministic machine,
suppose every computation path uses at most $s$ visited work cells in total. At every clock
$T$, evaluating the length-specific $T$-layer program gives the most recent bit emitted by
that time (false before any emission). The decider need not already have halted at $T$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §13.4.4, Theorem 13.15, p. 248,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For $S(n)\ge\log n$ and a language in deterministic space $S(n)$, the text bounds the size of
a branching program by $c^{S(n)}$ for some $c>1$. Correctness at each clock before or after
halting for these windows and output conventions is proved here. -/
theorem spaceQueryProgram_eval {w : List Bool} {s : ℕ} (hw : 0 < w.length) (hs : M.RunsInSpace w s)
    (T : ℕ) : (spaceQueryProgram M hw s T).eval w.get =
      (M.runFrom (M.initCfg w) T).output.getLast?.getD false := by
  let f := fun v (row : Node Q k w.length s → Fin w.length × (Bool → Node Q k w.length s)) =>
    (row v).2 (w.get (row v).1)
  have h (t : ℕ) : (List.replicate t (table M hw s)).foldl f (startNode M w.length s) =
      pack s (M.runFrom (M.initCfg w) t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ', List.foldl_append, ih, MultiTapeTM.runFrom_succ]
      exact advance_pack M hw _ (fits M hs t)
  exact congrArg (fun v => v.2.2) (h T)

private abbrev horizon (n s : ℕ) := (n + 2) * storageBound Bool Q k s

private theorem horizon_correct {s : ℕ} {w : List Bool} {b : Bool} (hs : M.RunsInSpace w s)
    (decides : M.Computes w [b]) :
    lastBit (M.runFrom (M.initCfg w) (horizon (Q := Q) (k := k) w.length s)).output = b := by
  obtain ⟨t, hh, out⟩ := decides
  have time := Cslib.Turing.MultiTapeTM.runsInTime_coreBound (tm := M)
    (fun u => hs (.ofDeterministic M w u)) ⟨t, hh⟩
  have stop := Cslib.Turing.MultiTapeTM.runsInTime_iff_halted.mp time
  rcases le_total t (horizon (Q := Q) (k := k) w.length s) with ht | ht
  · rw [M.runFrom_eq_of_halt _ ht hh, out]; rfl
  · rw [← M.runFrom_eq_of_halt _ ht stop, out]; rfl

private theorem width_bound (n s : ℕ) : Fintype.card (Node Q k n s) ≤
    2 * ((n + 2) * storageBound Bool Q k (k*s)) := by
  have h := card_boundedStorage_le (Symbol := Bool) (State := Q) (w := fun _ : Fin k => s)
    (s := k*s) (by simp)
  rw [show Fintype.card (Node Q k n s) = (n + 2) * (Fintype.card (Mem Q k s) * 2) by
    simp [Node, Mem]]
  calc (n + 2) * (Fintype.card (Mem Q k s) * 2)
       ≤ (n + 2) * (storageBound Bool Q k (k * s) * 2) := by gcongr
       _ = _ := by ring

omit [Fintype Q] in
/-- **Singly exponential branching programs for bounded-space decisions.**
Fix a deterministic machine with finite control, binary input, a read-only input head and a fixed
number of two-way work tapes over bits and blank. Suppose it halts on every word $w$ with the
single output bit $f(w)$ and visits at most $S(|w|)$ work cells in total across tapes. Assume
$S(n)\ge1$ and $n\le2^{S(n)}$. A single constant $c>1$ suffices for the following family:
at length $n$ one deterministic acyclic program computes $f$ on all $n$-bit assignments. It has at
most $c^{S(n)}$ nodes counting each width state in every query layer and the two Boolean exits.
The width includes the input head, every work head, all potentially nonblank cells, the control
label and the last output bit. No data-dependent program is chosen after the input is supplied.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §13.4.4, Theorem 13.15, p. 248,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For $S(n)\ge\log n$ and a language in deterministic space $S(n)$, the text bounds the size of
a branching program by $c^{S(n)}$ for some $c>1$. The all-inputs family for the fixed
two-sided tape model with $S(n)\ge1$, $n\le2^{S(n)}$ and both exits charged, including length
zero, is proved here. -/
theorem exists_queryLayers_of_space [Finite Q] (S : ℕ → ℕ) (f : List Bool → Bool)
    (space : ∀ w, M.RunsInSpace w (S w.length)) (decides : ∀ w, M.Computes w [f w])
    (pos : ∀ n, 0 < S n) (logs : ∀ n, n ≤ 2 ^ S n) :
    ∃ c : ℕ, 1 < c ∧ ∀ n, ∃ (W : Type) (_ : Fintype W) (P : QueryLayers n W),
      P.layers.length * Fintype.card W + 2 ≤ c ^ S n ∧ ∀ x, P.eval x = f (List.ofFn x) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨a, b, count⟩ := storageBound_le_pow (Symbol := Bool) (State := Q) (k := k)
  let B := 3 * (a + 1) * 2 ^ (b * (k + 1) + 1)
  have Bpos : 0 < B := by dsimp [B]; positivity
  have common (n u : ℕ) (hu : u ≤ (k + 1) * S n) :
      (n + 2) * storageBound Bool Q k u ≤ B ^ S n := by
    have base : n + 2 ≤ 3 * 2 ^ S n := by have := logs n; have := Nat.two_pow_pos (S n); omega
    calc (n + 2) * storageBound Bool Q k u ≤ (3 * 2 ^ S n) * (a * 2 ^ (b*u)) :=
          Nat.mul_le_mul base (count u)
      _ ≤ (3 * 2 ^ S n) * ((a + 1) * 2 ^ (b * ((k + 1) * S n))) := by gcongr; omega
      _ = (3 * (a + 1)) * (2 ^ (b * (k + 1) + 1)) ^ S n := by ring
      _ ≤ B ^ S n := by
        dsimp [B]; rw [mul_pow]; gcongr
        simpa using Nat.pow_le_pow_right (n := 3 * (a+1)) (by omega) (pos n)
  refine ⟨4 * B ^ 2, by nlinarith, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    let P : QueryLayers 0 Unit := ⟨(), [], fun _ => f []⟩
    refine ⟨Unit, inferInstance, P, ?_, by simp [P, QueryLayers.eval]⟩
    change 2 ≤ _
    exact le_trans (by nlinarith : 2 ≤ 4 * B ^ 2)
      (by simpa using Nat.pow_le_pow_right (n := 4 * B^2) (by nlinarith) (pos 0))
  · have hn' := Nat.pos_of_ne_zero hn
    let s := S n
    let T := horizon (Q := Q) (k := k) n s
    refine ⟨Node Q k n s, inferInstance, spaceQueryProgram M hn' s T, ?_, ?_⟩
    · have hw := width_bound (Q := Q) (k := k) n s
      have hT := common n s (by dsimp [s]; nlinarith)
      have hW := common n (k*s) (by dsimp [s]; nlinarith)
      have hprod := Nat.mul_le_mul hT (hw.trans (Nat.mul_le_mul_left 2 hW))
      have hpow : 1 ≤ B^s := Nat.one_le_pow _ _ Bpos
      change (List.replicate T _).length * _ + 2 ≤ _
      rw [List.length_replicate, mul_pow, ← pow_mul, Nat.mul_comm 2 (S n), pow_mul]
      have hfour : 4 ≤ 4 ^ S n := by simpa using Nat.pow_le_pow_right (n := 4) (by decide) (pos n)
      change T * Fintype.card _ ≤ _ at hprod
      nlinarith [Nat.mul_le_mul hfour (Nat.le_refl ((B^s)^2))]
    · intro x
      have allWords (m : ℕ) (hm : 0 < m) (w : List Bool) (hlen : w.length = m)
          (y : Fin m → Bool) (hy : ∀ i : Fin m, y i = w[i.val]'(by have := i.isLt; omega)) :
          (spaceQueryProgram M hm (S m) (horizon (Q := Q) (k := k) m (S m))).eval y = f w := by
        subst m
        have eq : y = w.get := funext hy
        rw [eq, spaceQueryProgram_eval M hm (space w)]
        exact horizon_correct M (space w) (decides w)
      exact allWords n hn' (List.ofFn x) (by simp) x (by intro i; simp)

end Cslib.Complexity.SpaceBranching
