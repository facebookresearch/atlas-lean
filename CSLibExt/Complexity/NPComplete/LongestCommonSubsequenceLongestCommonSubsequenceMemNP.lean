/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.FramedCNF.Block
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Batteries.Data.List.Lemmas
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.BoolClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# LONGEST COMMON SUBSEQUENCE belongs to NP

This module defines longest-common-subsequence instances, feasibility, and the decision problem
under the canonical bitstring encoding, and proves membership in `Cslib.Complexity.NP`.
Undecodable inputs are rejected. For a nonempty collection, a certificate is a common subsequence
of length exactly `K`, bounded by the raw input length. Empty collections use an empty certificate
and are accepted regardless of the length check.

A finite multi-stack machine checks the certificate against every string in order. Canonical
encoding conversions and the existing SUBSET-SUM verifier provide the polynomial-time length
check, without iterating over the value of the binary-encoded bound.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), LONGEST COMMON
SUBSEQUENCE; D. Maier, "The complexity of some problems on subsequences and supersequences"
(1978).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence

/-- **Longest-common-subsequence instances.** A longest-common-subsequence instance is a pair
$(R, K)$ of a finite list $R$ of binary strings (finite lists of booleans) and a natural number
$K$. -/
abbrev LongestCommonSubsequenceInstance := List (List Bool) × ℕ

/-- **Feasible longest-common-subsequence instances.** A longest-common-subsequence instance
$(R, K)$ is feasible when there is a binary string $w$ of length at least $K$ that is a
subsequence of every string in $R$, that is, $w$ is obtained from each string in $R$ by deleting
some of its entries. -/
def LongestCommonSubsequenceFeasible
    (i : LongestCommonSubsequenceInstance) : Prop :=
  ∃ common : List Bool, i.2 ≤ common.length ∧ ∀ s ∈ i.1, common.Sublist s

open Classical in
/-- **The LONGEST COMMON SUBSEQUENCE decision problem.** LONGEST COMMON SUBSEQUENCE is the
decision problem that accepts a bitstring $x$ exactly when $x$ decodes, under the canonical
bitstring encoding, to a feasible longest-common-subsequence instance. Bitstrings that do not
decode are rejected. -/
noncomputable def longestCommonSubsequenceDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := LongestCommonSubsequenceInstance) x with
  | some i => decide (LongestCommonSubsequenceFeasible i)
  | none => false

private theorem decoded_strings_member_length_le (x : List Bool) (strings : List (List Bool))
    (h : MetaMathlibExt.BitstringEncoding.bitDecode x = some strings)
    (s : List Bool) (hs : s ∈ strings) : s.length ≤ x.length := by
  change (MetaMathlibExt.BitstringEncoding.undelimitBlocks x).bind
    (List.mapM MetaMathlibExt.BitstringEncoding.bitDecode) = some strings at h
  obtain ⟨blocks, hb, hd⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  have hr := List.mapM_eq_some_iff_forall₂.mp hd
  clear h hb hd
  induction hr with
  | nil => simp at hs
  | @cons b t bs ts ht hts ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · have hl := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le ht
      simp only [List.map_cons, List.flatten_cons, List.length_append,
        MetaMathlibExt.BitstringEncoding.length_delimit]
      omega
    · have hl := ih hs
      simp only [List.map_cons, List.flatten_cons, List.length_append,
        MetaMathlibExt.BitstringEncoding.length_delimit]
      omega

private theorem decoded_instance_member_length_le (x : List Bool)
    (strings : List (List Bool)) (k : ℕ)
    (h : MetaMathlibExt.BitstringEncoding.bitDecode x = some (strings, k))
    (s : List Bool) (hs : s ∈ strings) : s.length ≤ x.length := by
  obtain ⟨p, r, rfl, hp, _⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  have hl := decoded_strings_member_length_le p strings hp s hs
  simp only [List.length_append, MetaMathlibExt.BitstringEncoding.length_delimit]
  omega


open Turing Function MetaMathlibExt.TM2Program
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding

private inductive Lab | row | block | rev | copy1 | copy2 | scan | endBit (b : Bool) | yes | no
  deriving DecidableEq

private instance : Fintype Lab where
  elems := ⟨↑[Lab.row, .block, .rev, .copy1, .copy2, .scan, .endBit false, .endBit true,
    .yes, .no], by decide⟩
  complete l := by cases l <;> first | decide | rename_i b; cases b <;> decide

private def prog : Lab → TM2.Stmt (fun _ : Fin 6 => Bool) Lab Bool
  | .row => .peek 0 (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .block) (.goto fun _ => .yes)
  | .block => Cslib.Complexity.FramedCNF.Block.read 0 2 some id .block .rev .no
  | .rev => moveB 2 3 some id .rev .copy1
  | .copy1 => moveB 1 5 some id .copy1 .copy2
  | .copy2 => splitB 5 1 4 some id id .copy2 .scan
  | .scan => .peek 3 (fun _ o => o.isSome) <| .branch id
      (.pop 3 (fun _ o => decide (o = some true)) <| .branch id
        (.peek 3 (fun _ o => o.isSome) <| .branch id
          (.pop 3 (fun _ o => o.getD false) <| .goto fun b => .endBit b)
          (.goto fun _ => .no))
        (.goto fun _ => .no))
      (.peek 4 (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => .row) (.goto fun _ => .no))
  | .endBit b => .pop 3 (fun _ o => decide (o = some false)) <| .branch id
      (.peek 4 (fun _ o => decide (o = some b)) <| .branch id
        (.pop 4 (fun _ _ => false) <| .goto fun _ => .scan)
        (.load (fun _ => false) <| .goto fun _ => .scan))
      (.goto fun _ => .no)
  | .yes | .no => .halt

private def st (a b c d e f : List Bool) : Fin 6 → List Bool
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

private theorem up3 (a b c d e f z : List Bool) :
    update (st a b c d e f) 3 z = st a b c z e f := by
  funext k
  fin_cases k <;> rfl

private theorem up4 (a b c d e f z : List Bool) :
    update (st a b c d e f) 4 z = st a b c d z f := by
  funext k
  fin_cases k <;> rfl

private def rowScan : List Bool → List Bool → Option (List Bool)
  | [], w => some w
  | true :: b :: false :: x, w =>
      rowScan x (if w.head? = some b then w.tail else w)
  | _, _ => none

private theorem rowScan_encode (s w : List Bool) :
    rowScan (bitEncode s) w = some [] ↔ w.Sublist s := by
  induction s generalizing w with
  | nil =>
    change rowScan [] w = some [] ↔ w.Sublist []
    simp [rowScan]
  | cons b s ih =>
    change rowScan (true :: b :: false :: bitEncode s) w = some [] ↔ _
    rw [rowScan, ih]
    cases w with
    | nil => simp
    | cons a w =>
      by_cases hab : a = b
      · subst a
        simp
      · simp [hab, List.sublist_cons_iff]

private theorem rowScan_step (r w c t x cw : List Bool) (b v : Bool) :
    Run prog 2 ⟨some .scan, v, st r w c (true :: b :: false :: x) cw t⟩
      ⟨some .scan, false,
        st r w c x (if cw.head? = some b then cw.tail else cw) t⟩ := by
  refine Run.head (d := ⟨some (.endBit b), b, st r w c (false :: x) cw t⟩) ?_
    (Run.single ?_)
  · simp [TM2.step, prog, TM2.stepAux, st, up3]
  · cases cw with
    | nil => simp [prog, TM2.stepAux, st, up3]
    | cons a cw =>
      by_cases hab : a = b <;> simp [prog, TM2.stepAux, st, up3, up4, hab]

private theorem rowScan_run (r w c t : List Bool) :
    ∀ (x cw : List Bool) (v : Bool), ∃ v' d e,
      RunLe prog (x.length + 1) ⟨some .scan, v, st r w c x cw t⟩
        ⟨some (if rowScan x cw = some [] then .row else .no), v', st r w c d e t⟩ ∧
      (rowScan x cw = some [] → d = [] ∧ e = [])
  | [], cw, v => by
    refine ⟨cw.isEmpty, [], cw, (Run.single ?_).le (by simp), ?_⟩
    · cases cw <;> simp [prog, TM2.stepAux, st, rowScan]
    · simp [rowScan]
  | false :: x, cw, v => by
    refine ⟨false, x, cw, (Run.single ?_).le (by simp), ?_⟩
    · simp [prog, TM2.stepAux, st, rowScan, up3]
    · simp [rowScan]
  | [true], cw, v => by
    refine ⟨false, [], cw, (Run.single ?_).le (by simp), ?_⟩
    · simp [prog, TM2.stepAux, st, rowScan, up3]
    · simp [rowScan]
  | [true, b], cw, v => by
    refine ⟨false, [], cw, ?_, ?_⟩
    · apply (Run.head (d := ⟨some (.endBit b), b, st r w c [] cw t⟩) ?_
        (Run.single ?_)).le (by simp)
      · simp [TM2.step, prog, TM2.stepAux, st, up3]
      · simp [prog, TM2.stepAux, st, rowScan, up3]
    · simp [rowScan]
  | true :: b :: true :: x, cw, v => by
    refine ⟨false, x, cw, ?_, ?_⟩
    · apply (Run.head (d := ⟨some (.endBit b), b, st r w c (true :: x) cw t⟩) ?_
        (Run.single ?_)).le (by simp)
      · simp [TM2.step, prog, TM2.stepAux, st, up3]
      · simp [prog, TM2.stepAux, st, rowScan, up3]
    · simp [rowScan]
  | true :: b :: false :: x, cw, v => by
    obtain ⟨v', d, e, hr, he⟩ := rowScan_run r w c t x
      (if cw.head? = some b then cw.tail else cw) false
    refine ⟨v', d, e, ?_, ?_⟩
    · rw [rowScan]
      exact ((rowScan_step r w c t x cw b v).le le_rfl |>.trans hr).mono (by simp; omega)
    · simpa only [rowScan] using he
termination_by x _ _ => x.length

private def allRows : ℕ → List Bool → List Bool → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | n + 1, x, w =>
      match MetaMathlibExt.BitstringEncoding.undelimit x with
      | none => false
      | some (p, r) => decide (rowScan p w = some []) && allRows n r w

private theorem blockRun (p r w : List Bool) (v : Bool) :
    Run prog (p.length + 1) ⟨some .block, v, st (delimit p ++ r) w [] [] [] []⟩
      ⟨some .rev, false, st r w p.reverse [] [] []⟩ := by
  obtain ⟨S, hr, hi, hb, hk⟩ := Cslib.Complexity.FramedCNF.Block.run_delimit
    (M := prog) (a := (0 : Fin 6)) (b := 2) (d := some) (g := id)
    (self := Lab.block) (good := Lab.rev) (bad := Lab.no) rfl (by decide) id
    (fun _ => rfl) p r v (st (delimit p ++ r) w [] [] [] []) (by simp [st])
  have he : S = st r w p.reverse [] [] [] := by
    funext k
    fin_cases k
    · exact hi
    · exact hk 1 (by decide) (by decide)
    · simpa [st] using hb
    · exact hk 3 (by decide) (by decide)
    · exact hk 4 (by decide) (by decide)
    · exact hk 5 (by decide) (by decide)
  simpa only [he] using hr

private theorem reverseRun (p r w : List Bool) (v : Bool) :
    ∃ v', Run prog (p.length + 1) ⟨some .rev, v, st r w p.reverse [] [] []⟩
      ⟨some .copy1, v', st r w [] p [] []⟩ := by
  obtain ⟨v', S, hr, hi, hb, hk⟩ := moveB_run
    (M := prog) (a := (2 : Fin 6)) (b := 3) (d := some) (g := id)
    (self := Lab.rev) (next := Lab.copy1) rfl (by decide)
    p.reverse p.reverse [] v (st r w p.reverse [] [] []) (by simp [st]) rfl rfl
  have he : S = st r w [] p [] [] := by
    funext k
    fin_cases k
    · exact hk 0 (by decide) (by decide)
    · exact hk 1 (by decide) (by decide)
    · exact hi
    · simpa [st] using hb
    · exact hk 4 (by decide) (by decide)
    · exact hk 5 (by decide) (by decide)
  exact ⟨v', by simpa only [List.length_reverse, he] using hr⟩

private theorem copyRun (p r w : List Bool) (v : Bool) :
    Run prog (2 * w.length + 2) ⟨some .copy1, v, st r w [] p [] []⟩
      ⟨some .scan, false, st r w [] p w []⟩ := by
  obtain ⟨S, hr, hw, ht, hc, hk⟩ := copyB_run
    (M := prog) (a := (1 : Fin 6)) (b := 4) (t := 5)
    (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
    (first := Lab.copy1) (second := Lab.copy2) (next := Lab.scan)
    rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
    w [] v (st r w [] p [] []) (by simp [st]) rfl rfl
  have he : S = st r w [] p w [] := by
    funext k
    fin_cases k
    · exact hk 0 (by decide) (by decide) (by decide)
    · exact hw
    · exact hk 2 (by decide) (by decide) (by decide)
    · exact hk 3 (by decide) (by decide) (by decide)
    · simpa [st] using hc
    · exact ht
  simpa only [he] using hr

private theorem rowsRun (fuel : ℕ) (x w : List Bool) (hx : x.length ≤ fuel) (v : Bool) :
    ∃ v' S, RunLe prog (x.length * (2 * w.length + 10) + 1)
      ⟨some .row, v, st x w [] [] [] []⟩
      ⟨some (if allRows fuel x w then .yes else .no), v', S⟩ := by
  induction fuel generalizing x v with
  | zero =>
    have he : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst x
    exact ⟨false, st [] w [] [] [] [],
      (Run.single (by simp [prog, TM2.stepAux, st, allRows])).le (by simp)⟩
  | succ fuel ih =>
    cases x with
    | nil =>
      exact ⟨false, st [] w [] [] [] [],
        (Run.single (by simp [prog, TM2.stepAux, st, allRows])).le (by simp)⟩
    | cons b xs =>
      have first : Run prog 1 ⟨some .row, v, st (b :: xs) w [] [] [] []⟩
          ⟨some .block, true, st (b :: xs) w [] [] [] []⟩ :=
        Run.single (by simp [prog, TM2.stepAux, st])
      cases hp : MetaMathlibExt.BitstringEncoding.undelimit (b :: xs) with
      | none =>
        obtain ⟨v', S, hr⟩ := Cslib.Complexity.FramedCNF.Block.run_none
          (M := prog) (a := (0 : Fin 6)) (b := 2) (d := some) (g := id)
          (self := Lab.block) (good := Lab.rev) (bad := Lab.no)
          rfl (by decide) id (fun _ => rfl) (b :: xs) true
          (st (b :: xs) w [] [] [] []) (by simp [st]) hp
        refine ⟨v', S, ?_⟩
        simp only [allRows, hp]
        exact ((first.le le_rfl).trans hr).mono (by simp [Nat.mul_add]; omega)
      | some pr =>
        obtain ⟨p, r⟩ := pr
        have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hp
        have hrlen : r.length ≤ fuel := by
          rw [he, List.length_append, length_delimit] at hx
          omega
        obtain ⟨v₁, hr₁⟩ := reverseRun p r w false
        have hr₀ := blockRun p r w true
        have hr₂ := copyRun p r w v₁
        obtain ⟨v₃, d, e, hr₃, hclear⟩ := rowScan_run r w [] [] p w false
        rw [he] at first
        have run := (((first.trans hr₀).trans hr₁).trans hr₂).le le_rfl |>.trans hr₃
        by_cases hscan : rowScan p w = some []
        · obtain ⟨rfl, rfl⟩ := hclear hscan
          simp only [hscan, ↓reduceIte] at run
          obtain ⟨v', S, ht⟩ := ih r hrlen v₃
          refine ⟨v', S, ?_⟩
          simp only [allRows, hp, hscan, decide_true, Bool.true_and]
          rw [he]
          apply (run.trans ht).mono
          simp only [List.length_append, length_delimit, Nat.add_mul, Nat.mul_add]
          omega
        · simp only [hscan, ↓reduceIte] at run
          refine ⟨v₃, st r w [] d e [], ?_⟩
          simp only [allRows, hp, hscan, decide_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte]
          rw [he]
          apply run.mono
          simp only [List.length_append, length_delimit, Nat.add_mul, Nat.mul_add]
          omega

private abbrev component : Cslib.Complexity.Host.Comp where
  K := Fin 6
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [0, 1, 2, 3, 4, 5]
  ks_nodup := by decide
  mem_ks := by decide

private theorem polyAllRows : MetaMathlibExt.ComplexityTheory.IsPolyTime
    (fun q : List Bool × List Bool => allRows q.1.length q.1 q.2) := by
  apply Cslib.Complexity.Host.isPolyTime_verifier (c := component)
    (cX := (0 : Fin 6)) (cW := 1) (gX := id) (gW := id)
    (start := Lab.row) (yes := Lab.yes) (no := Lab.no)
    (fun x w => allRows x.length x w)
    (Polynomial.C 12 * (Polynomial.X + 1) ^ 2) (by decide) (by decide) rfl rfl
  intro x w
  obtain ⟨v, S, hr⟩ := rowsRun x.length x w le_rfl false
  have he : update (update (fun _ : Fin 6 => ([] : List Bool)) 0 (x.map id)) 1
      (w.map id) = st x w [] [] [] [] := by
    funext k
    fin_cases k <;> simp [st]
  refine ⟨v, S, ?_⟩
  rw [he]
  exact hr.mono (by
    simp only [Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, pow_two]
    nlinarith)

private theorem rowScan_sound : ∀ (x w u : List Bool), rowScan x w = some u →
    ∃ s : List Bool, x = bitEncode s
  | [], _, _, _ => ⟨[], rfl⟩
  | true :: b :: false :: x, w, u, h => by
    obtain ⟨s, hs⟩ := rowScan_sound x (if w.head? = some b then w.tail else w) u h
    exact ⟨b :: s, by change true :: b :: false :: x = true :: b :: false :: bitEncode s; rw [hs]⟩
  | false :: x, w, u, h => by simp [rowScan] at h
  | [true], w, u, h => by simp [rowScan] at h
  | [true, b], w, u, h => by simp [rowScan] at h
  | true :: b :: true :: x, w, u, h => by simp [rowScan] at h
termination_by x _ _ _ => x.length

private theorem decoded_bools_eq (x : List Bool) (s : List Bool)
    (h : bitDecode x = some s) : x = bitEncode s := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some s at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  have hrel := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hrel with
  | nil => rfl
  | @cons b a bs as hb hrel ih =>
    have he : b = [a] := by
      cases b with
      | nil => cases hb
      | cons c b =>
        cases b with
        | nil =>
          change some c = some a at hb
          simpa using hb
        | cons d b => cases hb
    rw [he]
    change delimit [a] ++ (bs.map delimit).flatten = delimit [a] ++ bitEncode as
    rw [ih]

private theorem rowScan_spec (x w : List Bool) :
    rowScan x w = some [] ↔ ∃ s : List Bool, bitDecode x = some s ∧ w.Sublist s := by
  constructor
  · intro h
    obtain ⟨s, rfl⟩ := rowScan_sound x w [] h
    exact ⟨s, bitDecode_bitEncode s, (rowScan_encode s w).mp h⟩
  · rintro ⟨s, hd, hw⟩
    rw [decoded_bools_eq x s hd]
    exact (rowScan_encode s w).mpr hw

private theorem allRows_spec (fuel : ℕ) (x w : List Bool) :
    allRows fuel x w ↔ ∃ strings : List (List Bool),
      (undelimitBlocksAux fuel x).bind (List.mapM bitDecode) = some strings ∧
        ∀ s ∈ strings, w.Sublist s := by
  induction fuel generalizing x with
  | zero =>
    cases x <;> simp [allRows, undelimitBlocksAux]
  | succ fuel ih =>
    cases x with
    | nil => simp [allRows, undelimitBlocksAux]
    | cons b x =>
      cases hp : undelimit (b :: x) with
      | none => simp [allRows, undelimitBlocksAux, hp]
      | some pr =>
        obtain ⟨p, r⟩ := pr
        have hdec : ((undelimitBlocksAux fuel r).map (p :: ·)).bind
            (List.mapM bitDecode) =
            (bitDecode (α := List Bool) p).bind fun s =>
              ((undelimitBlocksAux fuel r).bind (List.mapM bitDecode)).map (s :: ·) := by
          cases h : undelimitBlocksAux fuel r with
          | none => cases bitDecode (α := List Bool) p <;> rfl
          | some bs =>
            simp only [Option.map_some, Option.bind_some, List.mapM_cons]
            cases bitDecode (α := List Bool) p <;>
              cases bs.mapM (bitDecode (α := List Bool)) <;> rfl
        simp only [allRows, hp, Bool.and_eq_true, decide_eq_true_eq, rowScan_spec, ih,
          undelimitBlocksAux, Option.bind_some, hdec, Option.bind_eq_some_iff,
          Option.map_eq_some_iff]
        constructor
        · rintro ⟨⟨s, hd, hs⟩, ⟨ss, ht, hss⟩⟩
          exact ⟨s :: ss, ⟨s, hd, ss, ht, rfl⟩,
            by simpa only [List.forall_mem_cons] using ⟨hs, hss⟩⟩
        · rintro ⟨ss, ⟨s, hd, ts, ht, rfl⟩, hss⟩
          exact ⟨⟨s, hd, hss s (by simp)⟩, ts, ht, fun t ht => hss t (by simp [ht])⟩

private theorem allRows_decode (x w : List Bool) :
    allRows x.length x w ↔ ∃ strings : List (List Bool),
      bitDecode x = some strings ∧ ∀ s ∈ strings, w.Sublist s :=
  allRows_spec x.length x w

open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp

private def guardInput (s : List Bool) : List Bool :=
  delimit (Cslib.Complexity.FramedCNF.normalizeNat
    (field false true (unframeBits (field true false s)))) ++
    marks (delimit (Computability.encodeNat 1)) (field false true s)

private def guardMask (s : List Bool) : List Bool := marks [true] (field false true s)

private def lengthGuard (q : List Bool × List Bool) : Bool :=
  SSVerify.ssCheck (guardInput (bitEncode q)) (guardMask (bitEncode q))

private theorem polyLengthGuard : IsPolyTime lengthGuard := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have htarg := ((((polyField true false).comp hu).comp (polyField false true)).comp
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit
  have hp : IsPolyTime guardInput := polyAppend htarg
    ((polyField false true).comp (polyBlocks [] (fun _ => [])
      (fun _ => delimit (Computability.encodeNat 1))))
  have hm : IsPolyTime guardMask :=
    (polyField false true).comp (polyBlocks [] (fun _ => []) (fun _ => [true]))
  have ht := (((((isPolyTime_dup.comp hp.map_fst).comp isPolyTime_swap).comp hm.map_fst).comp
    isPolyTime_swap).comp isPolyTime_ssCheck)
  obtain ⟨m⟩ := ht
  obtain ⟨mach⟩ := MetaMathlibExt.tm2ComputableInPolyTime_comp (f := id)
    (g := fun s => SSVerify.ssCheck (guardInput s) (guardMask s))
    Cslib.Complexity.DenseSAT.EncodeBits.computable m
  refine ⟨{ mach with outputsFun := fun q => ?_ }⟩
  exact mach.outputsFun (bitEncode q)

private theorem lengthGuard_spec (x w : List Bool) :
    lengthGuard (x, w) ↔ w.length = Computability.decodeNat (field false true x) := by
  have hmarks (l : List Bool) (mark : List Bool) : marks mark (bitEncode l) =
      (List.replicate l.length mark).flatten := by
    change marks mark ((l.map (fun b => [b])).map delimit).flatten = _
    simpa only [List.length_map] using marks_frames (l.map (fun b => [b])) mark
  have hmask (l : List Bool) : (List.replicate l.length [true]).flatten =
      List.replicate l.length true := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [List.replicate_succ, ih]
  have hones (n : ℕ) : (List.replicate n (delimit (Computability.encodeNat 1))).flatten =
      (List.replicate n 1).flatMap (fun a => delimit (Computability.encodeNat a)) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  simp only [lengthGuard, guardInput, guardMask]
  change SSVerify.ssCheck
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat
      (field false true (unframeBits (field true false (delimit (bitEncode x) ++ bitEncode w))))) ++
        marks (delimit (Computability.encodeNat 1))
          (field false true (delimit (bitEncode x) ++ bitEncode w)))
    (marks [true] (field false true (delimit (bitEncode x) ++ bitEncode w))) ↔ _
  simp only [field_delimit, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.nil_append, unframeBits_encode, hmarks, hmask, hones,
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  change SSVerify.ssCheck (encodeSS (List.replicate w.length 1)
    (Computability.decodeNat (field false true x))) (List.replicate w.length true) ↔ _
  rw [SSVerify.ssCheck_encode]
  have hpick : SSVerify.pick (List.replicate w.length 1) (List.replicate w.length true) =
      List.replicate w.length 1 := Cslib.Complexity.SSVerifierSum.pick_all _ _ (by simp)
  rw [hpick]
  simp

private theorem polyIsEmpty : IsPolyTime (List.isEmpty : List Bool → Bool) := by
  let step (_ _ : Bool) : Bool × List Bool := (false, [])
  have he (x : List Bool) (q : Bool) : scan step (fun b => [b]) q x = [q && x.isEmpty] := by
    induction x generalizing q with
    | nil => simp [scan]
    | cons b x ih => simp [scan, step, ih]
  have hh : IsPolyTime (fun x : List Bool => x.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun b _ => b)
  have ht := (polyScan step (fun b => [b]) true).comp hh
  simpa only [Function.comp_def, he, Bool.true_and, List.headD_cons] using ht

private def verify (q : List Bool × List Bool) : Bool :=
  ((undelimit q.1).isSome && allRows (field true false q.1).length
    (field true false q.1) q.2) && ((field true false q.1).isEmpty || lengthGuard q)

private theorem polyVerify : IsPolyTime verify := by
  have hvalid := Cslib.Complexity.isPolyTime_fst.comp polyUndelimitIsSome
  have hrows := (polyField true false).map_fst.comp polyAllRows
  have hempty := Cslib.Complexity.isPolyTime_fst.comp ((polyField true false).comp polyIsEmpty)
  have hnot : IsPolyTime Bool.not := isPolyTime_singleton.comp
    (isPolyTime_dup.comp (isPolyTime_heads fun b _ => !b))
  have hor := (polyCombinePair (hempty.comp hnot) (polyLengthGuard.comp hnot)).comp hnot
  have h := polyCombinePair (polyCombinePair hvalid hrows) hor
  unfold verify
  simpa only [Function.comp_def, Bool.not_and, Bool.not_not] using h

private theorem decoded_nil_iff (p : List Bool) :
    bitDecode (α := List (List Bool)) p = some [] ↔ p = [] := by
  constructor
  · intro hd
    change (undelimitBlocks p).bind (List.mapM bitDecode) = some [] at hd
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hd
    have hr := List.mapM_eq_some_iff_forall₂.mp hm
    cases hr
    exact Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  · rintro rfl
    rfl

private theorem verify_some (x w : List Bool) (strings : List (List Bool)) (k : ℕ)
    (hd : bitDecode x = some (strings, k)) :
    verify (x, w) ↔ strings = [] ∨ w.length = k ∧ ∀ s ∈ strings, w.Sublist s := by
  obtain ⟨p, r, rfl, hp, hk⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hd
  change some (Computability.decodeNat r) = some k at hk
  have hnat := Option.some.inj hk
  have hnil : p = [] ↔ strings = [] := by
    simpa only [hp, Option.some.injEq] using (decoded_nil_iff p).symm
  have hempty : p.isEmpty = true ↔ strings = [] := by
    simpa only [List.isEmpty_iff] using hnil
  have hrows : allRows p.length p w = true ↔ ∀ s ∈ strings, w.Sublist s := by
    rw [allRows_decode]
    simp [hp]
  have hlen : lengthGuard (delimit p ++ r, w) = true ↔ w.length = k := by
    simpa only [field_delimit, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, List.append_nil, hnat] using lengthGuard_spec (delimit p ++ r) w
  have hv : verify (delimit p ++ r, w) = true ↔
      (∀ s ∈ strings, w.Sublist s) ∧ (strings = [] ∨ w.length = k) := by
    simp only [verify, undelimit_delimit, Option.isSome_some, field_delimit,
      Bool.false_eq_true, ↓reduceIte, List.append_nil, Bool.true_and,
      Bool.and_eq_true, Bool.or_eq_true, hrows, hempty, hlen]
  rw [hv]
  constructor
  · rintro ⟨hs, hnil | hlen⟩
    · exact Or.inl hnil
    · exact Or.inr ⟨hlen, hs⟩
  · rintro (hnil | ⟨hlen, hs⟩)
    · subst strings
      exact ⟨by simp, Or.inl rfl⟩
    · exact ⟨hs, Or.inr hlen⟩

private theorem verify_none (x w : List Bool) (hd : bitDecode
    (α := LongestCommonSubsequenceInstance) x = none) : verify (x, w) = false := by
  cases hu : undelimit x with
  | none => simp [verify, hu]
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    rw [he] at hd ⊢
    cases hp : bitDecode (α := List (List Bool)) p with
    | none =>
      have hr : allRows p.length p w = false := by
        rw [Bool.eq_false_iff]
        simp [allRows_decode, hp]
      simp [verify, field_delimit, hr]
    | some strings =>
      unfold bitDecode MetaMathlibExt.BitstringEncoding.instProd at hd
      have hn : bitDecode (α := ℕ) r = some (Computability.decodeNat r) := rfl
      simp [hp, hn, undelimit_delimit] at hd

private theorem verifies (x : List Bool) :
    longestCommonSubsequenceDec x ↔ ∃ w : List Bool, w.length ≤ x.length ∧ verify (x, w) := by
  classical
  cases hd : bitDecode (α := LongestCommonSubsequenceInstance) x with
  | none => simp [longestCommonSubsequenceDec, hd, verify_none x _ hd]
  | some i =>
    obtain ⟨strings, k⟩ := i
    simp only [longestCommonSubsequenceDec, hd, decide_eq_true_eq, verify_some x _ strings k hd]
    constructor
    · rintro ⟨common, hk, hs⟩
      cases strings with
      | nil => exact ⟨[], Nat.zero_le _, Or.inl rfl⟩
      | cons s strings =>
        refine ⟨common.take k, ?_, Or.inr ⟨?_, ?_⟩⟩
        · exact (List.take_sublist k common).length_le.trans ((hs s (by simp)).length_le.trans
            (decoded_instance_member_length_le x (s :: strings) k hd s (by simp)))
        · simp [List.length_take, Nat.min_eq_left hk]
        · intro t ht
          exact (List.take_sublist k common).trans (hs t ht)
    · rintro ⟨w, _, hnil | ⟨hw, hs⟩⟩
      · subst strings
        exact ⟨List.replicate k false, by simp, by simp⟩
      · exact ⟨w, hw.symm.le, hs⟩
/-- **LONGEST COMMON SUBSEQUENCE of a list of binary strings belongs to NP.** The number of
strings is part of the input. A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem longestCommonSubsequence_mem_NP :
    longestCommonSubsequenceDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  simpa only [Polynomial.eval_X] using verifies x
end MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence
