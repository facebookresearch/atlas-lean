/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Data.Nat.Pairing
public import CSLibExt.Computability.Machines.BlumShubSmale
import Mathlib.Tactic

/-!
# Polynomial advice recovered from a single exact real constant

An advice slot contains one of three symbols: absent, false, or true. Store these as digits
zero, three, or six in base eight. Gaps between digits mean that a sign comparison suffices;
no floor instruction or unit-cost digit oracle is used. A quadratic pairing function locates
the slot at a specified length and position. This encoding makes no computability assumption
on the advice family, and hence none on the constant itself.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
web draft, Example 14.1, p. 255, and the first part of Remark 14.20, p. 263,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

public section

namespace Cslib.Complexity.RealAdvice

open MetaMathlibExt.ComplexityTheory

private def symbol : Option Bool → Fin 8
  | none => 0
  | some false => 3
  | some true => 6

private noncomputable def pack (s : ℕ → Option Bool) : ℝ := Real.ofDigits (fun i ↦ symbol (s i))

private theorem shift_eq (s : ℕ → Option Bool) :
    8 * pack s = (symbol (s 0)).val + pack (fun j ↦ s (j+1)) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun j ↦ symbol (s j)) 1
  change 8 * Real.ofDigits _ = _
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, Nat.cast_ofNat,
    zero_add, pow_one] at h
  change Real.ofDigits _ = _ + (8 : ℝ)⁻¹ * pack _ at h
  rw [h]; ring

private def step {K : Type*} [Field K] [LinearOrder K] (x : K) : Option Bool × K × ℕ :=
  let y := 8*x
  if y < 2 then (none, y, 2) else
    if y < 5 then (some false, y-3, 4) else (some true, y-6, 4)

private theorem step_pack (s : ℕ → Option Bool) :
    (step (pack s)).1 = s 0 ∧ (step (pack s)).2.1 = pack (fun j ↦ s (j+1)) := by
  have hn : 0 ≤ pack (fun j ↦ s (j+1)) := Real.ofDigits_nonneg _
  have hu : pack (fun j ↦ s (j+1)) ≤ 1 := Real.ofDigits_le_one _
  unfold step; rw [shift_eq]; cases h : s 0 with
  | none => norm_num [symbol]; split_ifs <;> simp_all <;> linarith
  | some b => cases b <;> norm_num [symbol] <;> split_ifs <;> simp_all <;> linarith

/-- **Reading an indexed advice slot by exact comparisons.**
Starting with a register value $x$, shift left one base-eight digit for every slot through
index $i$. The symbols zero, three and six encode absence and the two possible bit values.
The returned pair consists of the requested symbol and the number of field multiplications,
subtractions and strict comparisons performed. The thresholds are two and five after scaling.

Source: Arora and Barak, 8 January 2007 draft, Remark 14.20, p. 263,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes recovering binary
advice from a hardwired real. This reader and its operation count are defined here. -/
def probe {K : Type*} [Field K] [LinearOrder K] : ℕ → K → Option Bool × ℕ
  | 0, x => let (b,_,c) := step x; (b,c)
  | i+1, x =>
    let (_,y,c) := step x
    let (b,d) := probe i y
    (b,c+d)

private theorem probe_pack (s : ℕ → Option Bool) (i : ℕ) : (probe i (pack s)).1 = s i := by
  induction i generalizing s with
  | zero => simpa [probe] using (step_pack s).1
  | succ i ih => simp [probe, (step_pack s).2, ih (fun j ↦ s (j+1))]

private theorem probe_cost {K : Type*} [Field K] [LinearOrder K] (i : ℕ) (x : K) :
    (probe i x).2 ≤ 4 * (i+1) := by
  have hs (y : K) : (step y).2.2 ≤ 4 := by
    dsimp only [step]; split_ifs <;> norm_num
  induction i generalizing x with
  | zero => simpa [probe] using hs x
  | succ i ih =>
    change (step x).2.2 + (probe i (step x).2.1).2 ≤ _
    have := ih (step x).2.1; have := hs x; omega

/-- **Recovering the whole advice word at a specified input length.**
For a length $n$ and an upper bound $m$ on its advice length, scan the first $m$ positions in
the row with index $n$. Position $j$ has address $\operatorname{pair}(n,j)$. Preserve false
bits, omit absent slots, and return the resulting bitstring together with its total real-operation
count. Only the pairing and loop control operate on natural numbers.

Source: Arora and Barak, 8 January 2007 draft, Remark 14.20, p. 263,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This fixed reader implements the advice
recovery part of the source's real-constant simulation; no constant-time indexing is assumed. -/
def recover {K : Type*} [Field K] [LinearOrder K] (x : K) (n m : ℕ) : List Bool × ℕ :=
  let rows := (List.range m).map fun j ↦ probe (Nat.pair n j) x
  (rows.filterMap Prod.fst, (rows.map Prod.snd).sum)

private theorem filter_padded (a : List Bool) (m : ℕ) (hm : a.length ≤ m) :
    (List.range m).filterMap (fun j ↦ a[j]?) = a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => simp [List.filterMap_range_getElem?]
  | succ d ih => rw [Nat.add_succ, List.range_succ, List.filterMap_append, ih]; simp

/-- **One real stores every word in an arbitrary advice family.**
For any sequence $a_0,a_1,\ldots$ of finite Boolean strings there is a single constant
$x\in[0,1]$ that recovers $a_n$ for every $n$ and every bound $m\ge |a_n|$. Reading costs at most
$4m(n+m+1)^2$ exact arithmetic operations and comparisons. The list loop and integer pairing
are separate from this arithmetic count; every address is below $(n+m+1)^2$.

Source: Arora and Barak, 8 January 2007 draft, Example 14.1, p. 255, and Remark 14.20, p. 263,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source encodes a circuit family's
description in one real. The ragged advice encoding and this polynomial extraction bound are
proved here. The real constant need not itself be computable. -/
theorem exists_constant (a : ℕ → List Bool) : ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ n m,
    (a n).length ≤ m → (recover x n m).1 = a n ∧ (recover x n m).2 ≤ 4*m*(n+m+1)^2 := by
  let s (t : ℕ) := (a t.unpair.1)[t.unpair.2]?
  refine ⟨pack s, ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩, fun n m hm ↦ ⟨?_,?_⟩⟩
  · simpa [recover, List.filterMap_map, Function.comp_def, probe_pack, s] using
      filter_padded (a n) m hm
  · simp only [recover, List.map_map, Function.comp_def]
    have bound (j : ℕ) (hj : j < m) : (probe (Nat.pair n j) (pack s)).2 ≤ 4*(n+m+1)^2 := by
      apply (probe_cost ..).trans; apply Nat.mul_le_mul_left
      apply (Nat.pair_lt_max_add_one_sq n j).trans_le
      gcongr; omega
    have aux (l : List ℕ) (hl : ∀ j ∈ l, j < m) :
        (l.map fun j ↦ (probe (Nat.pair n j) (pack s)).2).sum ≤ l.length * (4*(n+m+1)^2) := by
      induction l with
      | nil => simp
      | cons j l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.succ_mul]
        exact (Nat.add_le_add (bound _ (hl _ (by simp)))
          (ih (fun i hi ↦ hl i (by simp [hi])))).trans_eq (Nat.add_comm ..)
    simpa [Nat.mul_left_comm, Nat.mul_assoc] using aux (List.range m) (by simp)

/-- **Polynomial advice can be supplied by one exact real and an ordinary verifier.**
For any language in $\mathrm{P/poly}$ there are a polynomial advice budget $p$, one real constant
and a fixed polynomial-time bitstring algorithm $R$. On input $w$ of length $n$, reading the
row of $p(n)$ slots recovers an advice word for which $R$ gives the correct answer. The real
reader performs at most $4p(n)(n+p(n)+1)^2$ field operations and strict comparisons. The ordinary
verifier retains its own polynomial time bound; precision of real operations is not charged.

Source: Arora and Barak, 8 January 2007 draft, Remark 14.20, p. 263,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text states that exact sign branching
with a real constant permits polynomial-time simulation of $\mathrm{P/poly}$. This proves its
advice simulation with a costed arithmetic reader and the library's polynomial-time verifier,
not an identification of a hybrid model with a particular BSS tape machine. -/
theorem ppoly_reader {L : DecisionProblem} (hL : L ∈ Classes.PPoly) :
    ∃ (p : Polynomial ℕ) (x : ℝ) (R : List Bool × List Bool → Bool),
      IsPolyTime R ∧ ∀ w : List Bool, let n := w.length; let m := p.eval n
        (L w ↔ R (w, (recover x n m).1) = true) ∧ (recover x n m).2 ≤ 4*m*(n+m+1)^2 := by
  obtain ⟨p,a,hb,R,hR,h⟩ := hL
  obtain ⟨x,_,hx⟩ := exists_constant a
  refine ⟨p,x,R,hR,fun w ↦ ?_⟩
  obtain ⟨he,hc⟩ := hx w.length (p.eval w.length) (hb _)
  exact ⟨he.symm ▸ h w,hc⟩

private noncomputable def binaryStore (s : ℕ → Bool) :=
  pack fun i ↦ if s i then some true else none

private theorem binary_shift (s : ℕ → Bool) :
    8 * binaryStore s = (if s 0 then 6 else 0) + binaryStore (fun j ↦ s (j + 1)) := by
  have h := shift_eq (fun i ↦ if s i then some true else none)
  cases he : s 0 <;> simpa [binaryStore, he, symbol] using h

private noncomputable def machine (x : ℝ) : BSS.Machine 1 6 where
  constants := ![x, 8, 4, 6, 0, 1]
  code := [.load (.direct 0) 0, .load (.direct 1) 1, .load (.direct 2) 2, .load (.direct 3) 3,
    .branchIndex .eq 0 1 11 5, .arith .mul (.direct 0) (.direct 1) (.direct 0),
    .branch .lt (.direct 0) (.direct 2) 7 8, .jump 9,
    .arith .sub (.direct 0) (.direct 0) (.direct 3), .decrementIndex 0, .jump 4,
    .arith .mul (.direct 0) (.direct 1) (.direct 0), .branch .lt (.direct 0) (.direct 2) 13 15,
    .load (.direct 0) 4, .jump 16, .load (.direct 0) 5, .incrementIndex 1, .halt 1]

private theorem loop (x : ℝ) (i : ℕ) (s : ℕ → Bool) (mem : ℕ → ℝ) (idx : Fin 2 → ℤ)
    (hm : mem 0 = binaryStore s) (h1 : mem 1 = 8) (h2 : mem 2 = 4) (h3 : mem 3 = 6)
    (hi : idx 0 = i) (hz : idx 1 = 0) :
    (machine x).runFrom ⟨4,mem,idx⟩ (6*i+7) = .halted [if s i then 1 else 0] := by
  have hh := binary_shift s
  have hlo : 0 ≤ binaryStore (fun j ↦ s (j+1)) := Real.ofDigits_nonneg _
  have hhi : binaryStore (fun j ↦ s (j+1)) ≤ 1 := Real.ofDigits_le_one _
  induction i generalizing mem idx s with
  | zero =>
    cases he : s 0
    · have hval : 8 * binaryStore s = binaryStore (fun j ↦ s (j+1)) := by
        simpa [he] using binary_shift s
      have hb : 8 * binaryStore s < 4 := by linarith
      norm_num [BSS.Machine.runFrom, BSS.Machine.step, machine, hm, h1, h2, hi, hz, hb, he]
    · have hval : 8 * binaryStore s = 6 + binaryStore (fun j ↦ s (j+1)) := by
        simpa [he] using binary_shift s
      have hb : ¬8 * binaryStore s < 4 := by linarith
      norm_num [BSS.Machine.runFrom, BSS.Machine.step, machine, hm, h1, h2, hi, hz, hb, he]
  | succ i ih =>
    rw [show 6 * (i + 1) + 7 = (6*i+7)+6 by omega]
    have ni : idx 0 ≠ idx 1 := by rw [hi,hz]; omega
    have next (m : ℕ → ℝ) (ix : Fin 2 → ℤ) (hm0 : m 0 = binaryStore (fun j ↦ s (j+1)))
        (hm1 : m 1 = 8) (hm2 : m 2 = 4) (hm3 : m 3 = 6) (hi0 : ix 0 = i) (hi1 : ix 1 = 0) :
        (machine x).runFrom ⟨4,m,ix⟩ (6*i+7) = .halted [if s (i+1) then 1 else 0] := by
      apply ih (fun j ↦ s (j+1)) m ix hm0 hm1 hm2 hm3 hi0 hi1
      all_goals first | apply binary_shift | apply Real.ofDigits_nonneg | apply Real.ofDigits_le_one
    generalize hf : 6*i+7 = fuel at next ⊢
    cases he : s 0
    · have hval : 8 * binaryStore s = binaryStore (fun j ↦ s (j+1)) := by
        simpa [he] using binary_shift s
      have hb : 8 * binaryStore s < 4 := by linarith
      simp only [BSS.Machine.runFrom, BSS.Machine.step, machine, Fin.isValue, List.length_cons,
        List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceLT, getElem?_pos,
        List.getElem_cons_succ, List.getElem_cons_zero, ni, ↓reduceIte, Option.map_some, h1, hm,
        Option.elim_some, OfNat.ofNat_ne_zero, h2, hb]
      apply next <;> simp_all
    · have hval : 8 * binaryStore s = 6 + binaryStore (fun j ↦ s (j+1)) := by
        simpa [he] using binary_shift s
      have hb : ¬8 * binaryStore s < 4 := by linarith
      simp only [BSS.Machine.runFrom, BSS.Machine.step, machine, Fin.isValue, List.length_cons,
        List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceLT, getElem?_pos,
        List.getElem_cons_succ, List.getElem_cons_zero, ni, ↓reduceIte, Option.map_some, h1, hm,
        Option.elim_some, OfNat.ofNat_ne_zero, h2, hb, h3]
      apply next <;> simp_all

/-- **A single finite real machine decides an arbitrary unary language.**
For any prescribed bits $s(0),s(1),\ldots$ there is one fixed exact-real register program with
one family-dependent constant and five small integer constants. On an input consisting of $i$
zeros it halts with the single real output bit $s(i)$ within $6i+11$ instruction dispatches.
It uses neither division, a floor operation nor an address derived from a real number.

Source: Arora and Barak, 8 January 2007 draft, Example 14.1, p. 255, and Remark 14.20, p. 263,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source explains why exact comparisons
and arbitrary real constants permit even noncomputable decision problems. This proves the unary
instance inside the register-machine semantics, with an explicit program and time bound. -/
theorem unary_machine (s : ℕ → Bool) : ∃ m : BSS.Machine 1 6, ∀ i : ℕ,
    m.runFrom (BSS.Configuration.init (List.replicate i 0)) (6*i+11) =
      .halted [if s i then 1 else 0] := by
  refine ⟨machine (binaryStore s), fun i ↦ ?_⟩
  rw [show 6*i+11 = (6*i+7)+4 by omega]
  generalize hf : 6*i+7 = fuel
  simp only [BSS.Machine.runFrom, BSS.Machine.step, machine, Fin.isValue, BSS.Configuration.init,
    List.getElem?_getD_replicate_default_eq, Nat.reduceAdd, List.length_replicate,
    List.length_cons, List.length_nil, zero_add, Nat.ofNat_pos, getElem?_pos,
    List.getElem_cons_zero, Matrix.cons_val_zero, Nat.one_lt_ofNat, List.getElem_cons_succ,
    Matrix.cons_val_one, Nat.reduceLT, Matrix.cons_val]
  rw [← hf]; apply loop <;> simp

end Cslib.Complexity.RealAdvice
