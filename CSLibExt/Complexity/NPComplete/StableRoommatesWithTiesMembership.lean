/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fin.Basic

import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Verifier.BinaryOrder
import CSLibExt.Computability.Complexity.FramedCNF.Block
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.CookLevin
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# STABLE ROOMMATES WITH TIES (weak stability, complete lists) belongs to NP

This module holds the definitions of STABLE ROOMMATES WITH TIES (weak stability, complete lists)
moved unchanged from `WantedExt.Complexity.NPComplete.StableRoommatesWithTiesWanted` and proves
membership in `Cslib.Complexity.NP` (`stableRoommatesWithTies_mem_NP`).

A certificate for a well-formed `n`-agent instance encodes an `n × n` matrix of Boolean pairs
`(m_{v,u}, b_{v,u})`, where `m_{v,u}` records `μ v = u` and `b_{v,u}` records whether `v` wants
to deviate with `u` (`u ≠ v` and either `μ v = v` or `rank i v u < rank i v (μ v)`). Three
polynomial-time multi-stack Turing machines check, respectively, that the instance has `n` rank
rows matching the binary agent count, that the certificate is a square matrix with symmetric `m`
and no mutually wanting pair `(b_{v,u}, b_{u,v})`, and that each rank row agrees with its
certificate row (unique partner per row and rank comparisons via `BinaryOrder`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StableRoommatesWithTies

/-- An instance: the number `n` of agents and the rank table; row `v`, entry `w` is the rank of
`w` in agent `v`'s preference list (smaller is better, equal ranks are ties). -/
abbrev StableRoommatesWithTiesInstance := ℕ × List (List ℕ)

/-- The rank of agent `w` in agent `v`'s preference list. -/
def rank (i : StableRoommatesWithTiesInstance) (v w : Fin i.1) : ℕ :=
  (i.2.getD v []).getD w 0

/-- The edge `vw` blocks the matching with partner function `μ`: `v ≠ w`, they are not matched
to each other, `v` is unmatched or strictly prefers `w` to its partner, and `w` is unmatched
or strictly prefers `v` to its partner. -/
def Blocks (i : StableRoommatesWithTiesInstance) (μ : Fin i.1 → Fin i.1) (v w : Fin i.1) :
    Prop :=
  v ≠ w ∧ μ v ≠ w ∧ (μ v = v ∨ rank i v w < rank i v (μ v)) ∧
    (μ w = w ∨ rank i w v < rank i w (μ w))

/-- Well-formedness of an instance: one rank row per agent, each with an entry for every
agent. -/
def WellFormed (i : StableRoommatesWithTiesInstance) : Prop :=
  i.2.length = i.1 ∧ ∀ row ∈ i.2, row.length = i.1

/-- The instance is solvable: some matching (an involutive partner function) is blocked by no
edge. -/
def StableRoommatesWithTiesFeasible (i : StableRoommatesWithTiesInstance) : Prop :=
  ∃ μ : Fin i.1 → Fin i.1, Function.Involutive μ ∧ ∀ v w, ¬ Blocks i μ v w

open Classical in
/-- STABLE ROOMMATES WITH TIES as a decision problem over bitstrings. -/
noncomputable def stableRoommatesWithTiesDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := StableRoommatesWithTiesInstance) x with
  | some i => decide (WellFormed i ∧ StableRoommatesWithTiesFeasible i)
  | none => false

/-! ### Certificate encoding and pure combinatorial specification -/

private def cellOk (c₁ c₂ : Bool × Bool) : Bool :=
  (c₁.1 == c₂.1) && !(c₁.2 && c₂.2)

private theorem cellOk_comm (c₁ c₂ : Bool × Bool) : cellOk c₁ c₂ = cellOk c₂ c₁ := by
  rcases c₁ with ⟨a, b⟩
  rcases c₂ with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private def encodeRow (cs : List (Bool × Bool)) : List Bool :=
  cs.flatMap fun c => [c.1, c.2]

private def decodeRow : List Bool → Option (List (Bool × Bool))
  | [] => some []
  | m :: b :: rest => (decodeRow rest).map ((m, b) :: ·)
  | [_] => none

private theorem decodeRow_encodeRow (cs : List (Bool × Bool)) :
    decodeRow (encodeRow cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨m, b⟩
    change decodeRow (m :: b :: encodeRow cs) = some ((m, b) :: cs)
    simp only [decodeRow, ih, Option.map_some]

private theorem encodeRow_length (cs : List (Bool × Bool)) :
    (encodeRow cs).length = 2 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (c.1 :: c.2 :: encodeRow cs).length = 2 * (cs.length + 1)
    simp only [List.length_cons, ih]
    omega

private def encodeMat (A : List (List (Bool × Bool))) : List Bool :=
  (A.map fun r => MetaMathlibExt.BitstringEncoding.delimit (encodeRow r)).flatten

private def decodeMat (w : List Bool) : Option (List (List (Bool × Bool))) :=
  (MetaMathlibExt.BitstringEncoding.undelimitBlocks w).bind (List.mapM decodeRow)

private theorem undelimitBlocks_flatten (bs : List (List Bool)) :
    MetaMathlibExt.BitstringEncoding.undelimitBlocks
      (bs.map MetaMathlibExt.BitstringEncoding.delimit).flatten = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons,
      Cslib.Complexity.PolynomialEncoding.blocks_delimit, ih, Option.map_some]

private theorem decodeMat_encodeMat (A : List (List (Bool × Bool))) :
    decodeMat (encodeMat A) = some A := by
  unfold decodeMat encodeMat
  have hmap : (A.map fun r => MetaMathlibExt.BitstringEncoding.delimit (encodeRow r)) =
      (A.map encodeRow).map MetaMathlibExt.BitstringEncoding.delimit := by
    simp [List.map_map, Function.comp_def]
  rw [hmap, undelimitBlocks_flatten, Option.bind_some]
  induction A with
  | nil => rfl
  | cons r rs ih =>
    simp [List.mapM_cons, decodeRow_encodeRow, ih]

private theorem encodeMat_length_square (A : List (List (Bool × Bool))) (n : ℕ)
    (hlen : A.length = n) (hrows : ∀ r ∈ A, r.length = n) :
    (encodeMat A).length = n * (4 * n + 1) := by
  have h : ∀ (B : List (List (Bool × Bool))), (∀ r ∈ B, r.length = n) →
      (encodeMat B).length = B.length * (4 * n + 1) := by
    intro B hB
    induction B with
    | nil => simp [encodeMat]
    | cons r rs ih =>
      have hr : r.length = n := hB r (by simp)
      have hrs := ih fun s hs => hB s (by simp [hs])
      simp only [encodeMat, List.map_cons, List.flatten_cons, List.length_append,
        MetaMathlibExt.BitstringEncoding.length_delimit, encodeRow_length, hr,
        List.length_cons, Nat.succ_mul] at hrs ⊢
      omega
  rw [h A hrows, hlen]

private theorem wellFormed_input_length_lb (x : List Bool) (i : StableRoommatesWithTiesInstance)
    (hd : MetaMathlibExt.BitstringEncoding.bitDecode x = some i) (hw : WellFormed i) :
    i.1 * (2 * i.1 + 1) ≤ x.length := by
  obtain ⟨p, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hd
  change (MetaMathlibExt.BitstringEncoding.undelimitBlocks r).bind
    (List.mapM MetaMathlibExt.BitstringEncoding.bitDecode) = some i.2 at hr
  obtain ⟨rawRows, hraw, hmap⟩ := Option.bind_eq_some_iff.mp hr
  have hflat := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hraw
  have hrel := List.mapM_eq_some_iff_forall₂.mp hmap
  have hlb : ∀ (bs : List (List Bool)) (rs : List (List ℕ)),
      List.Forall₂ (fun b row => MetaMathlibExt.BitstringEncoding.bitDecode b = some row) bs rs →
      (∀ row ∈ rs, row.length = i.1) →
      rs.length * (2 * i.1 + 1) ≤
        (bs.map MetaMathlibExt.BitstringEncoding.delimit).flatten.length := by
    intro bs rs hfor hrowlen
    induction hfor with
    | nil => simp
    | @cons b row bs rs hb _ ih =>
      have hbl := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb
      have hrl : row.length = i.1 := hrowlen row (by simp)
      have hrest := ih fun s hs => hrowlen s (by simp [hs])
      simp only [List.map_cons, List.flatten_cons, List.length_append,
        MetaMathlibExt.BitstringEncoding.length_delimit, List.length_cons]
      nlinarith
  have hrlen := hlb rawRows i.2 hrel hw.2
  rw [hw.1, ← hflat] at hrlen
  simp only [List.length_append]
  omega

private def peelRow (r0' : List (Bool × Bool)) :
    List (List (Bool × Bool)) → Option (List (List (Bool × Bool)))
  | [] => if r0'.isEmpty then some [] else none
  | r :: rs =>
    match r0', r with
    | c0 :: r0'', c :: r' =>
      if cellOk c0 c then (peelRow r0'' rs).map (r' :: ·) else none
    | _, _ => none

private theorem peelRow_length {r0' : List (Bool × Bool)} {rs rs' : List (List (Bool × Bool))}
    (h : peelRow r0' rs = some rs') : rs'.length = rs.length := by
  induction rs generalizing r0' rs' with
  | nil =>
    cases r0' with
    | nil =>
      simp only [peelRow, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
      subst h
      rfl
    | cons _ _ => simp [peelRow] at h
  | cons r rs ih =>
    cases r0' with
    | nil => simp [peelRow] at h
    | cons c0 r0'' =>
      cases r with
      | nil => simp [peelRow] at h
      | cons c r' =>
        simp only [peelRow] at h
        split at h
        · obtain ⟨tl, htl, rfl⟩ := Option.map_eq_some_iff.mp h
          simp [ih htl]
        · cases h

private def matOk : List (List (Bool × Bool)) → Bool
  | [] => true
  | r0 :: rs =>
    match r0 with
    | [] => false
    | c0 :: r0' =>
      if cellOk c0 c0 then
        match _h : peelRow r0' rs with
        | some rs' => matOk rs'
        | none => false
      else false
termination_by A => A.length
decreasing_by
  have := peelRow_length _h
  simp only [List.length_cons]
  omega

private theorem peelRow_iff (r0' : List (Bool × Bool)) (rs : List (List (Bool × Bool))) :
    (∃ rs', peelRow r0' rs = some rs') ↔
      r0'.length = rs.length ∧ ∀ (i : ℕ) (hi : i < rs.length),
        ∃ c r', rs[i] = c :: r' ∧ cellOk (r0'.getD i (false, false)) c = true := by
  induction rs generalizing r0' with
  | nil =>
    cases r0' with
    | nil => simp [peelRow]
    | cons _ _ => simp [peelRow]
  | cons r rs ih =>
    cases r0' with
    | nil => simp [peelRow]
    | cons c0 r0'' =>
      cases r with
      | nil =>
        simp only [peelRow, reduceCtorEq, exists_false, false_iff, not_and]
        intro _ h
        obtain ⟨c, r', heq, -⟩ := h 0 (Nat.zero_lt_succ _)
        simp at heq
      | cons c r' =>
        simp only [peelRow]
        by_cases hok : cellOk c0 c = true
        · simp only [hok, ↓reduceIte, Option.map_eq_some_iff]
          constructor
          · rintro ⟨_, tl, htl, rfl⟩
            obtain ⟨hlen, hall⟩ := (ih r0'').mp ⟨tl, htl⟩
            refine ⟨by simp [hlen], fun i hi => ?_⟩
            cases i with
            | zero => exact ⟨c, r', rfl, hok⟩
            | succ j => exact hall j (by simpa using hi)
          · rintro ⟨hlen, hall⟩
            have htl_ex : ∃ tl, peelRow r0'' rs = some tl := (ih r0'').mpr
              ⟨by simpa using hlen, fun j hj => hall (j + 1) (by simpa using hj)⟩
            obtain ⟨tl, htl⟩ := htl_ex
            exact ⟨r' :: tl, tl, htl, rfl⟩
        · simp only [hok, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, exists_false,
            false_iff, not_and]
          intro _ h
          obtain ⟨c', r'', heq, hc⟩ := h 0 (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact hok hc

private theorem peelRow_getD {r0' : List (Bool × Bool)} {rs rs' : List (List (Bool × Bool))}
    (h : peelRow r0' rs = some rs') :
    r0'.length = rs.length ∧ rs'.length = rs.length ∧
      ∀ (i : ℕ) (hi : i < rs.length),
        ∃ c, rs[i] = c :: rs'[i]'(by rw [peelRow_length h]; exact hi) ∧
          cellOk (r0'.getD i (false, false)) c = true := by
  induction rs generalizing r0' rs' with
  | nil =>
    cases r0' with
    | nil =>
      simp only [peelRow, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    | cons _ _ => simp [peelRow] at h
  | cons r rs ih =>
    cases r0' with
    | nil => simp [peelRow] at h
    | cons c0 r0'' =>
      cases r with
      | nil => simp [peelRow] at h
      | cons c r' =>
        simp only [peelRow] at h
        split at h
        · rename_i hok
          obtain ⟨tl, htl, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨hlen, htl_len, hall⟩ := ih htl
          refine ⟨by simp [hlen], by simp [htl_len], fun i hi => ?_⟩
          cases i with
          | zero => exact ⟨c, rfl, hok⟩
          | succ j => exact hall j (by simpa using hi)
        · cases h

private theorem matOk_iff (A : List (List (Bool × Bool))) :
    matOk A = true ↔
      (∀ r ∈ A, r.length = A.length) ∧
      ∀ (v u : ℕ), v < A.length → u < A.length →
        cellOk ((A.getD v []).getD u (false, false))
          ((A.getD u []).getD v (false, false)) = true := by
  induction hn : A.length generalizing A with
  | zero =>
    obtain rfl : A = [] := List.eq_nil_of_length_eq_zero hn
    simp [matOk]
  | succ k ih =>
    cases A with
    | nil => simp at hn
    | cons r0 rs =>
      have hk : rs.length = k := by simpa using hn
      cases r0 with
      | nil =>
        simp only [matOk, Bool.false_eq_true, false_iff, not_and]
        intro hlen _
        have := hlen [] (by simp)
        simp at this
      | cons c0 r0' =>
        unfold matOk
        dsimp only
        by_cases h00 : cellOk c0 c0 = true
        · simp only [h00, ↓reduceIte]
          cases hp : peelRow r0' rs with
          | none =>
            simp only [Bool.false_eq_true, false_iff]
            rintro ⟨hlen, hsym⟩
            have hex : ∃ rs', peelRow r0' rs = some rs' := (peelRow_iff r0' rs).mpr (by
              refine ⟨by have := hlen (c0 :: r0') (by simp); simp at this; omega, fun i hi => ?_⟩
              have hri : rs[i].length = k + 1 :=
                hlen rs[i] (List.mem_cons_of_mem _ (List.getElem_mem hi))
              cases hr : rs[i] with
              | nil => simp [hr] at hri
              | cons c r' =>
                refine ⟨c, r', rfl, ?_⟩
                have hs := hsym 0 (i + 1) (Nat.zero_lt_succ _) (by omega)
                simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hr] using hs)
            obtain ⟨rs', hrs'⟩ := hex
            rw [hp] at hrs'
            cases hrs'
          | some rs' =>
            obtain ⟨hr0', hrs'_len, hstep⟩ := peelRow_getD hp
            rw [ih rs' (hrs'_len.trans hk)]
            constructor
            · rintro ⟨hlen', hsym'⟩
              refine ⟨?_, ?_⟩
              · intro r hr
                rcases List.mem_cons.mp hr with rfl | hr
                · simp [hr0', hk]
                · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
                  obtain ⟨c, hci, -⟩ := hstep i hi
                  have h' := hlen' (rs'[i]'(by omega)) (List.getElem_mem (by omega))
                  rw [hci, List.length_cons, h']
              · intro v u hv hu
                cases v with
                | zero =>
                  cases u with
                  | zero => simpa using h00
                  | succ u =>
                    have hu' : u < rs.length := by omega
                    obtain ⟨c, hcu, hok⟩ := hstep u hu'
                    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu', hcu] using hok
                | succ v =>
                  have hv' : v < rs.length := by omega
                  cases u with
                  | zero =>
                    obtain ⟨c, hcv, hok⟩ := hstep v hv'
                    rw [cellOk_comm]
                    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv', hcv] using hok
                  | succ u =>
                    have hu' : u < rs.length := by omega
                    obtain ⟨cv, hcv, -⟩ := hstep v hv'
                    obtain ⟨cu, hcu, -⟩ := hstep u hu'
                    have hs := hsym' v u (by omega) (by omega)
                    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv',
                      List.getElem?_eq_getElem hu',
                      List.getElem?_eq_getElem (show v < rs'.length by omega),
                      List.getElem?_eq_getElem (show u < rs'.length by omega), hcv, hcu] using hs
            · rintro ⟨hlen, hsym⟩
              refine ⟨?_, ?_⟩
              · intro r' hr'
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'
                have hi' : i < rs.length := by omega
                obtain ⟨c, hci, -⟩ := hstep i hi'
                have hri := hlen rs[i] (List.mem_cons_of_mem _ (List.getElem_mem hi'))
                rw [hci, List.length_cons] at hri
                omega
              · intro v u hv hu
                have hv' : v < rs.length := by omega
                have hu' : u < rs.length := by omega
                have hv'' : v < rs'.length := by omega
                have hu'' : u < rs'.length := by omega
                obtain ⟨cv, hcv, -⟩ := hstep v hv'
                obtain ⟨cu, hcu, -⟩ := hstep u hu'
                have hs := hsym (v + 1) (u + 1) (by omega) (by omega)
                simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv',
                  List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hv'',
                  List.getElem?_eq_getElem hu'', hcv, hcu] using hs
        · simp only [h00, Bool.false_eq_true, ↓reduceIte, false_iff, not_and]
          intro _ hsym
          have hs := hsym 0 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          exact h00 (by simpa using hs)

private def pass1Aux (d : ℕ) (past : Bool) (acc : Option (Bool × ℕ)) :
    List ℕ → List (Bool × Bool) → Option (Bool × ℕ)
  | [], [] => acc
  | r :: rs, (m, _) :: cs =>
    let isDiag := (d == 0) && !past
    let d' := d - 1
    let past' := past || (d == 0)
    if m then
      match acc with
      | some _ => none
      | none => pass1Aux d' past' (some (isDiag, r)) rs cs
    else
      pass1Aux d' past' acc rs cs
  | _, _ => none

private theorem pass1Aux_some_iff (v : ℕ) (rs : List ℕ) (cs : List (Bool × Bool))
    (selfM : Bool) (rstar : ℕ) :
    pass1Aux v false none rs cs = some (selfM, rstar) ↔
      rs.length = cs.length ∧
      ∃ p < cs.length,
        (cs.getD p (false, false)).1 = true ∧
        (∀ u < cs.length, (cs.getD u (false, false)).1 = true → u = p) ∧
        selfM = decide (p = v) ∧ rstar = rs.getD p 0 := by
  have gen : ∀ (u : ℕ) (acc : Option (Bool × ℕ)) (rs : List ℕ) (cs : List (Bool × Bool)),
      pass1Aux (v - u) (decide (v < u)) acc rs cs = some (selfM, rstar) ↔
        rs.length = cs.length ∧
        match acc with
        | some (sm, r0) =>
          (∀ j < cs.length, (cs.getD j (false, false)).1 = false) ∧ selfM = sm ∧ rstar = r0
        | none =>
          ∃ j < cs.length,
            (cs.getD j (false, false)).1 = true ∧
            (∀ k < cs.length, (cs.getD k (false, false)).1 = true → k = j) ∧
            selfM = decide (u + j = v) ∧ rstar = rs.getD j 0 := by
    intro u acc rs cs
    induction rs generalizing u acc cs with
    | nil =>
      cases cs with
      | nil =>
        cases acc with
        | none => simp [pass1Aux]
        | some a =>
          rcases a with ⟨sm, r0⟩
          simp [pass1Aux, eq_comm]
      | cons _ _ =>
        cases acc <;> simp [pass1Aux]
    | cons r rs ih =>
      cases cs with
      | nil =>
        cases acc <;> simp [pass1Aux]
      | cons c cs =>
        rcases c with ⟨m, b⟩
        have hdiag : ((v - u == 0) && !decide (v < u)) = decide (u = v) := by
          by_cases h1 : u = v
          · subst h1; simp
          · by_cases h2 : v < u
            · simp [h2, h1]
            · have : v - u ≠ 0 := by omega
              simp [h1, h2, this]
        have hd' : v - u - 1 = v - (u + 1) := by omega
        have hp' : (decide (v < u) || (v - u == 0)) = decide (v < u + 1) := by
          by_cases h1 : v < u
          · have : v < u + 1 := by omega
            simp [h1, this]
          · by_cases h2 : u = v
            · subst h2; simp
            · have h3 : ¬ (v < u + 1) := by omega
              have h4 : v - u ≠ 0 := by omega
              simp [h1, h3, h4]
        simp only [pass1Aux, hdiag, hd', hp']
        cases m with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih (u + 1) acc cs]
          cases acc with
          | some a =>
            rcases a with ⟨sm, r0⟩
            simp only [List.length_cons, Nat.add_right_cancel_iff]
            constructor
            · rintro ⟨hlen, hall, hsm, hr0⟩
              refine ⟨hlen, fun j hj => ?_, hsm, hr0⟩
              cases j with
              | zero => rfl
              | succ j => exact hall j (by omega)
            · rintro ⟨hlen, hall, hsm, hr0⟩
              exact ⟨hlen, fun j hj => hall (j + 1) (by omega), hsm, hr0⟩
          | none =>
            simp only [List.length_cons, Nat.add_right_cancel_iff]
            constructor
            · rintro ⟨hlen, j, hj, hmj, huniq, hsm, hr0⟩
              refine ⟨hlen, j + 1, by omega, hmj, fun k hk hmk => ?_, ?_, hr0⟩
              · cases k with
                | zero => simp at hmk
                | succ k => exact congrArg Nat.succ (huniq k (by omega) hmk)
              · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsm
            · rintro ⟨hlen, j, hj, hmj, huniq, hsm, hr0⟩
              cases j with
              | zero => simp at hmj
              | succ j =>
                refine ⟨hlen, j, by omega, hmj, fun k hk hmk => ?_, ?_, hr0⟩
                · have := huniq (k + 1) (by omega) hmk
                  omega
                · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsm
        | true =>
          simp only [↓reduceIte]
          cases acc with
          | some a =>
            simp only [reduceCtorEq, false_iff, not_and]
            intro _ h _ _
            have h0 := h 0 (Nat.zero_lt_succ _)
            simp at h0
          | none =>
            rw [ih (u + 1) (some (decide (u = v), r)) cs]
            simp only [List.length_cons, Nat.add_right_cancel_iff]
            constructor
            · rintro ⟨hlen, hall, hsm, hr0⟩
              refine ⟨hlen, 0, Nat.zero_lt_succ _, rfl, fun k hk hmk => ?_,
                by simpa using hsm, hr0⟩
              cases k with
              | zero => rfl
              | succ k =>
                have hf := hall k (by omega)
                simp only [List.getD_cons_succ, hf] at hmk
                cases hmk
            · rintro ⟨hlen, j, hj, hmj, huniq, hsm, hr0⟩
              have hj0 : j = 0 := (huniq 0 (Nat.zero_lt_succ _) rfl).symm
              subst hj0
              refine ⟨hlen, fun k hk => ?_, by simpa using hsm, hr0⟩
              cases hck : (cs.getD k (false, false)).1 with
              | false => rfl
              | true =>
                have := huniq (k + 1) (by omega) hck
                omega
  simpa using gen 0 none rs cs

private def pass2Aux (d : ℕ) (past selfM : Bool) (rstar : ℕ) :
    List ℕ → List (Bool × Bool) → Bool
  | [], [] => true
  | r :: rs, (_, b) :: cs =>
    let isDiag := (d == 0) && !past
    let d' := d - 1
    let past' := past || (d == 0)
    let ok := isDiag || b || (!selfM && !(decide (r < rstar)))
    ok && pass2Aux d' past' selfM rstar rs cs
  | _, _ => false

private theorem pass2Aux_iff (v : ℕ) (selfM : Bool) (rstar : ℕ)
    (rs : List ℕ) (cs : List (Bool × Bool)) :
    pass2Aux v false selfM rstar rs cs = true ↔
      rs.length = cs.length ∧
      ∀ u < cs.length, u ≠ v →
        (selfM = true ∨ rs.getD u 0 < rstar) →
        (cs.getD u (false, false)).2 = true := by
  have gen : ∀ (u : ℕ) (rs : List ℕ) (cs : List (Bool × Bool)),
      pass2Aux (v - u) (decide (v < u)) selfM rstar rs cs = true ↔
        rs.length = cs.length ∧
        ∀ j < cs.length, u + j ≠ v →
          (selfM = true ∨ rs.getD j 0 < rstar) →
          (cs.getD j (false, false)).2 = true := by
    intro u rs cs
    induction rs generalizing u cs with
    | nil => cases cs <;> simp [pass2Aux]
    | cons r rs ih =>
      cases cs with
      | nil => simp [pass2Aux]
      | cons c cs =>
        rcases c with ⟨m, b⟩
        have hdiag : ((v - u == 0) && !decide (v < u)) = decide (u = v) := by
          by_cases h1 : u = v
          · subst h1; simp
          · by_cases h2 : v < u
            · simp [h2, h1]
            · have : v - u ≠ 0 := by omega
              simp [h1, h2, this]
        have hd' : v - u - 1 = v - (u + 1) := by omega
        have hp' : (decide (v < u) || (v - u == 0)) = decide (v < u + 1) := by
          by_cases h1 : v < u
          · have : v < u + 1 := by omega
            simp [h1, this]
          · by_cases h2 : u = v
            · subst h2; simp
            · have h3 : ¬ (v < u + 1) := by omega
              have h4 : v - u ≠ 0 := by omega
              simp [h1, h3, h4]
        simp only [pass2Aux, hdiag, hd', hp', Bool.and_eq_true, ih (u + 1) cs,
          List.length_cons, Nat.add_right_cancel_iff]
        have hok : ((decide (u = v) || b || (!selfM && !decide (r < rstar))) = true) ↔
            (u ≠ v → (selfM = true ∨ r < rstar) → b = true) := by
          cases selfM <;> cases b <;> by_cases huv : u = v <;> by_cases hlt : r < rstar <;>
            simp [huv, hlt]
        rw [hok]
        constructor
        · rintro ⟨h0, hlen, hrest⟩
          refine ⟨hlen, fun j hj hne hw => ?_⟩
          cases j with
          | zero => exact h0 (by simpa using hne) hw
          | succ j => exact hrest j (by omega) (by omega) hw
        · rintro ⟨hlen, hall⟩
          exact ⟨fun hne hw => hall 0 (Nat.zero_lt_succ _) (by simpa using hne) hw,
            hlen, fun j hj hne hw => hall (j + 1) (by omega) (by omega) hw⟩
  simpa using gen 0 rs cs

private def rowOk (v : ℕ) (rs : List ℕ) (cs : List (Bool × Bool)) : Bool :=
  match pass1Aux v false none rs cs with
  | none => false
  | some (selfM, rstar) => pass2Aux v false selfM rstar rs cs

private def rowsOk (v : ℕ) : List (List ℕ) → List (List (Bool × Bool)) → Bool
  | [], [] => true
  | r :: rs, c :: cs => rowOk v r c && rowsOk (v + 1) rs cs
  | _, _ => false

private theorem rowsOk_iff (rows : List (List ℕ)) (A : List (List (Bool × Bool))) :
    rowsOk 0 rows A = true ↔
      rows.length = A.length ∧
      ∀ v < A.length, rowOk v (rows.getD v []) (A.getD v []) = true := by
  have gen : ∀ (k : ℕ) (rows : List (List ℕ)) (A : List (List (Bool × Bool))),
      rowsOk k rows A = true ↔
        rows.length = A.length ∧
        ∀ j < A.length, rowOk (k + j) (rows.getD j []) (A.getD j []) = true := by
    intro k rows A
    induction rows generalizing k A with
    | nil => cases A <;> simp [rowsOk]
    | cons r rs ih =>
      cases A with
      | nil => simp [rowsOk]
      | cons c cs =>
        simp only [rowsOk, Bool.and_eq_true, ih (k + 1) cs, List.length_cons,
          Nat.add_right_cancel_iff]
        constructor
        · rintro ⟨h0, hlen, hrest⟩
          refine ⟨hlen, fun j hj => ?_⟩
          cases j with
          | zero => simpa using h0
          | succ j =>
            have := hrest j (by omega)
            rwa [show k + 1 + j = k + (j + 1) by omega] at this
        · rintro ⟨hlen, hall⟩
          refine ⟨by simpa using hall 0 (Nat.zero_lt_succ _), hlen, fun j hj => ?_⟩
          have := hall (j + 1) (by omega)
          rwa [show k + (j + 1) = k + 1 + j by omega] at this
  simpa using gen 0 rows A

private theorem spec_iff (i : StableRoommatesWithTiesInstance) :
    (WellFormed i ∧ StableRoommatesWithTiesFeasible i) ↔
      ∃ A : List (List (Bool × Bool)),
        i.2.length = i.1 ∧ matOk A = true ∧ rowsOk 0 i.2 A = true := by
  constructor
  · rintro ⟨hw, μ, hinv, hstab⟩
    let A : List (List (Bool × Bool)) :=
      List.ofFn fun v : Fin i.1 =>
        List.ofFn fun u : Fin i.1 =>
          (decide (μ v = u), decide (v ≠ u ∧ (μ v = v ∨ rank i v u < rank i v (μ v))))
    have hAlen : A.length = i.1 := by simp [A]
    have hAget (v u : ℕ) (hv : v < i.1) (hu : u < i.1) :
        (A.getD v []).getD u (false, false) =
          (decide (μ ⟨v, hv⟩ = ⟨u, hu⟩),
           decide ((⟨v, hv⟩ : Fin i.1) ≠ ⟨u, hu⟩ ∧
             (μ ⟨v, hv⟩ = ⟨v, hv⟩ ∨ rank i ⟨v, hv⟩ ⟨u, hu⟩ < rank i ⟨v, hv⟩ (μ ⟨v, hv⟩)))) := by
      simp [A, List.getD_eq_getElem?_getD, hv, hu]
    refine ⟨A, hw.1, ?_, ?_⟩
    · rw [matOk_iff]
      refine ⟨?_, ?_⟩
      · intro r hr
        simp only [A, List.mem_ofFn] at hr
        obtain ⟨v, rfl⟩ := hr
        simp [hAlen]
      · intro v u hv hu
        rw [hAlen] at hv hu
        rw [hAget v u hv hu, hAget u v hu hv]
        simp only [cellOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_decide]
        constructor
        · constructor
          · intro h; rw [← h, hinv]
          · intro h; rw [← h, hinv]
        · by_cases h1 : (⟨v, hv⟩ : Fin i.1) ≠ ⟨u, hu⟩ ∧
            (μ ⟨v, hv⟩ = ⟨v, hv⟩ ∨ rank i ⟨v, hv⟩ ⟨u, hu⟩ < rank i ⟨v, hv⟩ (μ ⟨v, hv⟩))
          · right
            intro h2
            have hne_mu : μ ⟨v, hv⟩ ≠ ⟨u, hu⟩ := by
              intro hEq
              rcases h1.2 with hself | hlt
              · exact h1.1 (hEq.symm.trans hself).symm
              · rw [hEq] at hlt
                exact Nat.lt_irrefl _ hlt
            exact hstab ⟨v, hv⟩ ⟨u, hu⟩ ⟨h1.1, hne_mu, h1.2, h2.2⟩
          · exact Or.inl h1
    · rw [rowsOk_iff]
      refine ⟨hw.1.trans hAlen.symm, fun v hv => ?_⟩
      rw [hAlen] at hv
      have hrv : (i.2.getD v []).length = i.1 := by
        have hv' : v < i.2.length := by rw [hw.1]; exact hv
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv', Option.getD_some]
        exact hw.2 _ (List.getElem_mem hv')
      have hAv : (A.getD v []).length = i.1 := by
        simp [A, List.getD_eq_getElem?_getD, hv]
      have hp1 : pass1Aux v false none (i.2.getD v []) (A.getD v []) =
          some (decide (μ ⟨v, hv⟩ = ⟨v, hv⟩), rank i ⟨v, hv⟩ (μ ⟨v, hv⟩)) := by
        rw [pass1Aux_some_iff]
        refine ⟨hrv.trans hAv.symm, (μ ⟨v, hv⟩).val, by rw [hAv]; exact (μ ⟨v, hv⟩).isLt, ?_, ?_,
          ?_, ?_⟩
        · rw [hAget v (μ ⟨v, hv⟩).val hv (μ ⟨v, hv⟩).isLt]
          simp
        · intro u hu hmu
          rw [hAv] at hu
          rw [hAget v u hv hu] at hmu
          simp only [decide_eq_true_eq] at hmu
          exact (congrArg Fin.val hmu).symm
        · simp [Fin.ext_iff]
        · rfl
      unfold rowOk
      rw [hp1]
      rw [pass2Aux_iff]
      refine ⟨hrv.trans hAv.symm, fun u hu huv hwants => ?_⟩
      rw [hAv] at hu
      rw [hAget v u hv hu]
      simp only [decide_eq_true_eq]
      refine ⟨fun h => huv (congrArg Fin.val h).symm, ?_⟩
      rcases hwants with hsm | hlt
      · left
        exact decide_eq_true_iff.mp hsm
      · right
        exact hlt
  · rintro ⟨A, hlen_i, hmat, hrows⟩
    rw [matOk_iff] at hmat
    rw [rowsOk_iff] at hrows
    obtain ⟨hAsq, hAsym⟩ := hmat
    obtain ⟨hrowLen, hrowAll⟩ := hrows
    have hAlen : A.length = i.1 := hrowLen.symm.trans hlen_i
    have hrow_spec : ∀ v : Fin i.1,
        ∃ (p : Fin i.1),
          (i.2.getD v.val []).length = i.1 ∧
          ((A.getD v.val []).getD p.val (false, false)).1 = true ∧
          (∀ u : Fin i.1, ((A.getD v.val []).getD u.val (false, false)).1 = true → u = p) ∧
          (∀ u : Fin i.1, u ≠ v →
            (p = v ∨ rank i v u < rank i v p) →
            ((A.getD v.val []).getD u.val (false, false)).2 = true) := by
      intro v
      have hv : v.val < A.length := by omega
      have hok := hrowAll v.val hv
      unfold rowOk at hok
      cases hp1 : pass1Aux v.val false none (i.2.getD v.val []) (A.getD v.val []) with
      | none =>
        change (match pass1Aux v.val false none (i.2.getD v.val []) (A.getD v.val []) with
          | none => false
          | some (selfM, rstar) =>
              pass2Aux v.val false selfM rstar (i.2.getD v.val []) (A.getD v.val [])) = true at hok
        rw [hp1] at hok
        simp at hok
      | some sr =>
        rcases sr with ⟨selfM, rstar⟩
        change (match pass1Aux v.val false none (i.2.getD v.val []) (A.getD v.val []) with
          | none => false
          | some (selfM, rstar) =>
              pass2Aux v.val false selfM rstar (i.2.getD v.val []) (A.getD v.val [])) = true at hok
        rw [hp1] at hok
        obtain ⟨h1len, p, hp_lt, hmp, huniq, rfl, rfl⟩ := (pass1Aux_some_iff ..).mp hp1
        obtain ⟨-, h2all⟩ := (pass2Aux_iff ..).mp hok
        have hAv : (A.getD v.val []).length = i.1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some,
            hAsq _ (List.getElem_mem hv), hAlen]
        have hp' : p < i.1 := by omega
        refine ⟨⟨p, hp'⟩, h1len.trans hAv, hmp, fun u hu => Fin.ext (huniq u.val (by omega) hu),
          fun u huv hw => ?_⟩
        apply h2all u.val (by omega) (fun h => huv (Fin.ext h))
        rcases hw with hpv | hlt
        · left
          simp only [decide_eq_true_eq]
          exact congrArg Fin.val hpv
        · right; exact hlt
    have hw : WellFormed i := by
      refine ⟨hlen_i, fun row hrow => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hrow
      have hv' : v < i.1 := by omega
      obtain ⟨-, hlen, -⟩ := hrow_spec ⟨v, hv'⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv] using hlen
    refine ⟨hw, ?_⟩
    choose μ hμ_len hμ_true hμ_uniq hμ_wants using hrow_spec
    refine ⟨μ, ?_, ?_⟩
    · intro v
      have hsym := hAsym v.val (μ v).val (by omega) (by omega)
      simp only [cellOk, Bool.and_eq_true, beq_iff_eq] at hsym
      have hrev : ((A.getD (μ v).val []).getD v.val (false, false)).1 = true :=
        hsym.1.symm.trans (hμ_true v)
      exact (hμ_uniq (μ v) v hrev).symm
    · intro v u hblk
      obtain ⟨hvu, -, hvw, huw⟩ := hblk
      have h1 : ((A.getD v.val []).getD u.val (false, false)).2 = true :=
        hμ_wants v u hvu.symm hvw
      have h2 : ((A.getD u.val []).getD v.val (false, false)).2 = true :=
        hμ_wants u v hvu huw
      have hsym := hAsym v.val u.val (by omega) (by omega)
      unfold cellOk at hsym
      rw [h1, h2] at hsym
      simp at hsym

/-! ### Shared TM2 helpers -/

namespace TMHelpers

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding

/-- Skip a framed bit block on stack `a` without pushing its payload anywhere. -/
private def skipBlock {K Λ : Type} {Γ : K → Type} (a : K) (d : Γ a → Option Bool)
    (self good bad : Λ) : TM2.Stmt Γ Λ Bool :=
  .peek a (fun _ o => isBit d o) <| .branch id
    (.pop a (fun _ o => bitOf d o) <| .branch id
      (.peek a (fun _ o => isBit d o) <| .branch id
        (.pop a (fun _ _ => false) <| .goto fun _ => self)
        (.goto fun _ => bad))
      (.goto fun _ => good))
    (.goto fun _ => bad)

private theorem skipBlock_run_delimit {K Λ : Type} [DecidableEq K] {Γ : K → Type}
    {M : Λ → TM2.Stmt Γ Λ Bool} {a : K} {d : Γ a → Option Bool} {self good bad : Λ}
    (hM : M self = skipBlock a d self good bad)
    (ga : Bool → Γ a) (hga : ∀ c, d (ga c) = some c)
    (payload : List Bool) : ∀ (tail : List (Γ a)) (v : Bool) (S : ∀ k, List (Γ k)),
      S a = (delimit payload).map ga ++ tail →
      Run M (payload.length + 1) ⟨some self, v, S⟩ ⟨some good, false, update S a tail⟩ := by
  induction payload with
  | nil =>
    intro tail v S hS
    apply Run.single
    simp [hM, skipBlock, TM2.stepAux, isBit, bitOf, delimit, hS, hga]
  | cons c payload ih =>
    intro tail v S hS
    let A := (delimit payload).map ga ++ tail
    have h1 : TM2.step M ⟨some self, v, S⟩ = some ⟨some self, false, update S a A⟩ := by
      simp [TM2.step, hM, skipBlock, TM2.stepAux, isBit, bitOf, delimit, hS, hga, A]
    have h2 := ih tail false (update S a A) (by simp [A])
    rw [update_idem] at h2
    exact (Run.head h1 h2).of_eq (by simp)

private theorem skipBlock_run_none {K Λ : Type} [DecidableEq K] {Γ : K → Type}
    {M : Λ → TM2.Stmt Γ Λ Bool} {a : K} {d : Γ a → Option Bool} {self good bad : Λ}
    (hM : M self = skipBlock a d self good bad)
    (ga : Bool → Γ a) (hga : ∀ c, d (ga c) = some c)
    (input : List Bool) (v : Bool) (S : ∀ k, List (Γ k))
    (hS : S a = input.map ga) (hn : undelimit input = none) :
    ∃ v' S', RunLe M (input.length + 1) ⟨some self, v, S⟩ ⟨some bad, v', S'⟩ := by
  cases input with
  | nil =>
    refine ⟨false, S, 1, by simp, Run.single ?_⟩
    simp [hM, skipBlock, TM2.stepAux, isBit, bitOf, hS]
  | cons c input =>
    cases c with
    | false => simp [undelimit] at hn
    | true =>
      cases input with
      | nil =>
        refine ⟨false, update S a [], 1, by simp, Run.single ?_⟩
        simp [hM, skipBlock, TM2.stepAux, isBit, bitOf, hS, hga]
      | cons c input =>
        have h1 : Run M 1 ⟨some self, v, S⟩ ⟨some self, false, update S a (input.map ga)⟩ := by
          apply Run.single
          simp [hM, skipBlock, TM2.stepAux, isBit, bitOf, hS, hga]
        have hn' : undelimit input = none := by simpa [undelimit] using hn
        obtain ⟨v', S', hr⟩ := skipBlock_run_none hM ga hga input false
          (update S a (input.map ga)) (by simp) hn'
        exact ⟨v', S', ((h1.le le_rfl).trans hr).mono (by simp; omega)⟩
termination_by input.length

end TMHelpers

/-! ### Machine 1: outer framing and row-count check against binary `n` -/

namespace CountCheck

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Recursive Cslib.Complexity.FramedCNF Computability

private def incBits : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incBits bs

private theorem incBits_encodeNat (k : ℕ) : incBits (encodeNat k) = encodeNat (k + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · subst hk; rfl
    · conv_lhs => rw [encodeNat_eq_cons hk]
      conv_rhs => rw [encodeNat_eq_cons (by omega)]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h1 : (k + 1) % 2 = 1 := by omega
        have h2 : (k + 1) / 2 = k / 2 := by omega
        simp [h, h1, h2, incBits]
      · have h1 : (k + 1) % 2 = 0 := by omega
        have h2 : (k + 1) / 2 = k / 2 + 1 := by omega
        simp [h, h1, h2, incBits, ih (k / 2) (by omega)]

private theorem size_le_self (k : ℕ) : k.size ≤ k := by
  have hk : k < 2 ^ k := by
    induction k with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  exact Nat.size_le.mpr hk

private def checkCount (x : List Bool) : Bool :=
  match undelimit x with
  | none => false
  | some (p, r) =>
    match undelimitBlocks r with
    | none => false
    | some bs => decide (bs.length = decodeNat p)

private inductive Lab
  | readP | normP | revP | rowLoop | skipRow | inc | incRest | cmp | yes | no
  deriving DecidableEq

private instance instFintypeLab : Fintype Lab where
  elems := ⟨↑[Lab.readP, .normP, .revP, .rowLoop, .skipRow, .inc, .incRest, .cmp,
    .yes, .no], by decide⟩
  complete l := by cases l <;> decide

private def prog : Lab → TM2.Stmt (fun _ : Fin 6 => Bool) Lab Bool
  | .readP => Block.read 0 1 some id .readP .normP .no
  | .normP => .peek 1 (fun _ o => decide (o = some false)) <| .branch id
      (.push 1 (fun _ => true) (.goto fun _ => .revP)) (.goto fun _ => .revP)
  | .revP => moveB 1 2 some id .revP .rowLoop
  | .rowLoop => .peek 0 (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .skipRow) (.goto fun _ => .cmp)
  | .skipRow => TMHelpers.skipBlock 0 some .skipRow .inc .no
  | .inc => .pop 3 (fun _ o => o.getD false) <| .branch id
      (.push 4 (fun _ => false) (.goto fun _ => .inc))
      (.push 3 (fun _ => true) (.goto fun _ => .incRest))
  | .incRest => moveB 4 3 some id .incRest .rowLoop
  | .cmp =>
      .peek 2 (fun _ o => o.isSome) <| .branch id
        (.peek 3 (fun _ o => o.isSome) <| .branch id
          (.pop 2 (fun _ o => o.getD false) <| .branch id
            (.pop 3 (fun _ o => o.getD false) <| .branch id
              (.goto fun _ => .cmp) (.goto fun _ => .no))
            (.pop 3 (fun _ o => o.getD false) <| .branch id
              (.goto fun _ => .no) (.goto fun _ => .cmp)))
          (.goto fun _ => .no))
        (.peek 3 (fun _ o => o.isSome) <| .branch id
          (.goto fun _ => .no) (.goto fun _ => .yes))
  | .yes | .no => .halt

private def st (x j t c s w : List Bool) : Fin 6 → List Bool
  | 0 => x | 1 => j | 2 => t | 3 => c | 4 => s | _ => w

private theorem update_st (x j t c s w z : List Bool) (k : Fin 6) :
    update (st x j t c s w) k z =
      st (if k = 0 then z else x) (if k = 1 then z else j)
        (if k = 2 then z else t) (if k = 3 then z else c)
        (if k = 4 then z else s) (if k = 5 then z else w) := by
  funext i; fin_cases k <;> fin_cases i <;> rfl

private theorem inc_run (x t c s w : List Bool) (v : Bool) :
    ∃ v', RunLe prog (2 * c.length + s.length + 2)
      ⟨some .inc, v, st x [] t c s w⟩
      ⟨some .rowLoop, v', st x [] t (s.reverse ++ incBits c) [] w⟩ := by
  induction c generalizing s v with
  | nil =>
    have h1 : Run prog 1 ⟨some .inc, v, st x [] t [] s w⟩
        ⟨some .incRest, false, st x [] t [true] s w⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st, update_st])
    obtain ⟨v', S, h2, h4, h3, hk⟩ := moveB_run (M := prog) (a := (4 : Fin 6)) (b := 3)
      (d := some) (g := id) (self := .incRest) (next := .rowLoop) rfl (by decide)
      s s [] false (st x [] t [true] s w) (by simp [st]) rfl rfl
    have hS : S = st x [] t (s.reverse ++ [true]) [] w := by
      funext k
      fin_cases k
      · exact hk 0 (by decide) (by decide)
      · exact hk 1 (by decide) (by decide)
      · exact hk 2 (by decide) (by decide)
      · simpa [st] using h3
      · exact h4
      · exact hk 5 (by decide) (by decide)
    rw [hS] at h2
    exact ⟨v', (h1.trans h2).le (by simp; omega)⟩
  | cons b c ih =>
    cases b with
    | false =>
      have h1 : Run prog 1 ⟨some .inc, v, st x [] t (false :: c) s w⟩
          ⟨some .incRest, false, st x [] t (true :: c) s w⟩ :=
        Run.single (by simp [prog, TM2.stepAux, st, update_st])
      obtain ⟨v', S, h2, h4, h3, hk⟩ := moveB_run (M := prog) (a := (4 : Fin 6)) (b := 3)
        (d := some) (g := id) (self := .incRest) (next := .rowLoop) rfl (by decide)
        s s [] false (st x [] t (true :: c) s w) (by simp [st]) rfl rfl
      have hS : S = st x [] t (s.reverse ++ true :: c) [] w := by
        funext k
        fin_cases k
        · exact hk 0 (by decide) (by decide)
        · exact hk 1 (by decide) (by decide)
        · exact hk 2 (by decide) (by decide)
        · simpa [st] using h3
        · exact h4
        · exact hk 5 (by decide) (by decide)
      rw [hS] at h2
      exact ⟨v', (h1.trans h2).le (by simp; omega)⟩
    | true =>
      have h1 : Run prog 1 ⟨some .inc, v, st x [] t (true :: c) s w⟩
          ⟨some .inc, true, st x [] t c (false :: s) w⟩ :=
        Run.single (by simp [prog, TM2.stepAux, st, update_st])
      obtain ⟨v', h2⟩ := ih (false :: s) true
      refine ⟨v', ?_⟩
      simpa [incBits, List.reverse_cons, List.append_assoc] using
        ((h1.le le_rfl).trans h2).mono (by simp; omega)

private theorem cmp_run (a b w : List Bool) (v : Bool) :
    ∃ v' S, RunLe prog (a.length + 1) ⟨some .cmp, v, st [] [] a b [] w⟩
      ⟨some (if a = b then .yes else .no), v', S⟩ := by
  induction a generalizing b v with
  | nil =>
    cases b with
    | nil =>
      exact ⟨false, st [] [] [] [] [] w,
        (Run.single (by simp [prog, TM2.stepAux, st])).le (by simp)⟩
    | cons y b =>
      exact ⟨true, st [] [] [] (y :: b) [] w,
        (Run.single (by simp [prog, TM2.stepAux, st])).le (by simp)⟩
  | cons x a ih =>
    cases b with
    | nil =>
      exact ⟨false, st [] [] (x :: a) [] [] w,
        (Run.single (by simp [prog, TM2.stepAux, st])).le (by simp)⟩
    | cons y b =>
      by_cases hxy : x = y
      · subst hxy
        have h1 : Run prog 1 ⟨some .cmp, v, st [] [] (x :: a) (x :: b) [] w⟩
            ⟨some .cmp, x, st [] [] a b [] w⟩ :=
          Run.single (by cases x <;> simp [prog, TM2.stepAux, st, update_st])
        obtain ⟨v', S, h2⟩ := ih b x
        refine ⟨v', S, ?_⟩
        simpa using ((h1.le le_rfl).trans h2).mono (by omega)
      · refine ⟨y, st [] [] a b [] w, ?_⟩
        have h1 : Run prog 1 ⟨some .cmp, v, st [] [] (x :: a) (y :: b) [] w⟩
            ⟨some .no, y, st [] [] a b [] w⟩ :=
          Run.single (by cases x <;> cases y <;> simp_all [prog, TM2.stepAux, st, update_st])
        have hne : x :: a ≠ y :: b := by simp [hxy]
        simpa [hne] using h1.le (by simp)

private theorem loop_run (B : ℕ) (w : List Bool) (r : List Bool) (n k : ℕ)
    (hB : k + r.length ≤ B) (v : Bool) :
    ∃ v' S, RunLe prog (r.length * (2 * B + 5) + n.size + 3)
      ⟨some .rowLoop, v, st r [] (encodeNat n) (encodeNat k) [] w⟩
      ⟨some (if (undelimitBlocks r).map (fun bs => decide (k + bs.length = n)) = some true
             then .yes else .no), v', S⟩ := by
  cases r with
  | nil =>
    have h1 : Run prog 1 ⟨some .rowLoop, v, st [] [] (encodeNat n) (encodeNat k) [] w⟩
        ⟨some .cmp, false, st [] [] (encodeNat n) (encodeNat k) [] w⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st])
    obtain ⟨v', S, h2⟩ := cmp_run (encodeNat n) (encodeNat k) w false
    have heq : (encodeNat n = encodeNat k) ↔ k = n := by
      constructor
      · intro h
        have := congrArg decodeNat h
        simp only [decode_encodeNat] at this
        exact this.symm
      · rintro rfl; rfl
    have hnil : undelimitBlocks [] = some [] := rfl
    refine ⟨v', S, ?_⟩
    simp only [hnil, Option.map_some, List.length_nil, Nat.add_zero, Option.some.injEq,
      decide_eq_true_eq]
    simp only [heq] at h2
    exact ((h1.le le_rfl).trans h2).mono (by
      simp only [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]; omega)
  | cons b xs =>
    have h1 : Run prog 1 ⟨some .rowLoop, v, st (b :: xs) [] (encodeNat n) (encodeNat k) [] w⟩
        ⟨some .skipRow, true, st (b :: xs) [] (encodeNat n) (encodeNat k) [] w⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st])
    cases hu : undelimit (b :: xs) with
    | none =>
      obtain ⟨v', S, h2⟩ := TMHelpers.skipBlock_run_none (M := prog) (a := (0 : Fin 6))
        (d := some) (self := .skipRow) (good := .inc) (bad := .no) rfl id (fun _ => rfl)
        (b :: xs) true (st (b :: xs) [] (encodeNat n) (encodeNat k) [] w) (by simp [st]) hu
      have hnone : undelimitBlocks (b :: xs) = none := by
        unfold undelimitBlocks
        simp [undelimitBlocksAux, hu]
      refine ⟨v', S, ?_⟩
      simp only [hnone, Option.map_none, reduceCtorEq, ↓reduceIte]
      exact ((h1.le le_rfl).trans h2).mono (by simp [Nat.mul_add]; omega)
    | some pr =>
      obtain ⟨blk, rest⟩ := pr
      have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      have _hlen : rest.length < (b :: xs).length := by
        rw [he, List.length_append, length_delimit]; omega
      have hB' : (k + 1) + rest.length ≤ B := by
        rw [he, List.length_append, length_delimit] at hB; omega
      have h2 := TMHelpers.skipBlock_run_delimit (M := prog) (a := (0 : Fin 6))
        (d := some) (self := .skipRow) (good := .inc) (bad := .no) rfl id (fun _ => rfl)
        blk rest true (st (delimit blk ++ rest) [] (encodeNat n) (encodeNat k) [] w)
        (by simp [st])
      rw [update_st] at h2
      simp only [↓reduceIte, Fin.reduceEq] at h2
      obtain ⟨v₁, h3⟩ := inc_run rest (encodeNat n) (encodeNat k) [] w false
      simp only [List.reverse_nil, List.nil_append, incBits_encodeNat] at h3
      obtain ⟨v', S, h4⟩ := loop_run B w rest n (k + 1) hB' v₁
      have hblocks : undelimitBlocks (b :: xs) = (undelimitBlocks rest).map (blk :: ·) := by
        rw [he, Cslib.Complexity.PolynomialEncoding.blocks_delimit]
      have hcond : ((undelimitBlocks (b :: xs)).map (fun bs => decide (k + bs.length = n)) =
          some true) ↔
          ((undelimitBlocks rest).map (fun bs => decide (k + 1 + bs.length = n)) = some true) := by
        rw [hblocks]
        cases undelimitBlocks rest with
        | none => simp
        | some bs =>
          simp only [Option.map_some, List.length_cons, Option.some.injEq, decide_eq_true_eq]
          omega
      rw [he] at h1
      have htot := (((h1.trans h2).le le_rfl).trans h3).trans h4
      rw [← he] at htot
      refine ⟨v', S, ?_⟩
      simp only [hcond]
      apply htot.mono
      have hklen : (encodeNat k).length ≤ B := by
        rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
        exact (size_le_self k).trans (by omega)
      have hblen : (b :: xs).length = 2 * blk.length + 1 + rest.length := by
        rw [he, List.length_append, length_delimit]
      simp only [List.length_nil]
      rw [hblen, Nat.add_mul]
      nlinarith
termination_by r.length

private abbrev comp : Cslib.Complexity.Host.Comp where
  K := Fin 6
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [0, 1, 2, 3, 4, 5]
  ks_nodup := by decide
  mem_ks := by decide

private theorem polyCheckCount : MetaMathlibExt.ComplexityTheory.IsPolyTime
    (fun q : List Bool × List Bool => checkCount q.1) := by
  apply Cslib.Complexity.Host.isPolyTime_verifier (c := comp)
    (cX := (0 : Fin 6)) (cW := 5) (gX := id) (gW := id)
    (start := .readP) (yes := .yes) (no := .no) (fun x _ => checkCount x)
    (Polynomial.C 12 * (Polynomial.X + 1) ^ 2) (by decide) (by decide) rfl rfl
  intro x w
  have hi : update (update (fun _ : Fin 6 => ([] : List Bool)) 0 (x.map id)) 5 (w.map id) =
      st x [] [] [] [] w := by
    funext k; fin_cases k <;> simp [st]
  rw [hi]
  cases hu : undelimit x with
  | none =>
    obtain ⟨v', S, hr⟩ := Block.run_none (M := prog) (a := (0 : Fin 6)) (b := 1)
      (d := some) (g := id) (self := .readP) (good := .normP) (bad := .no)
      rfl (by decide) id (fun _ => rfl) x false (st x [] [] [] [] w) (by simp [st]) hu
    refine ⟨v', S, ?_⟩
    simp only [checkCount, hu, Bool.false_eq_true, ↓reduceIte]
    exact hr.mono (by
      simp only [Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, pow_two]
      nlinarith)
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    obtain ⟨S₁, h1, h1x, h1p, h1k⟩ := Block.run_delimit (M := prog) (a := (0 : Fin 6)) (b := 1)
      (d := some) (g := id) (self := .readP) (good := .normP) (bad := .no)
      rfl (by decide) id (fun _ => rfl) p r false (st (delimit p ++ r) [] [] [] [] w)
      (by simp [st])
    have hS₁ : S₁ = st r p.reverse [] [] [] w := by
      funext k
      fin_cases k
      · exact h1x
      · simpa [st] using h1p
      · exact h1k 2 (by decide) (by decide)
      · exact h1k 3 (by decide) (by decide)
      · exact h1k 4 (by decide) (by decide)
      · exact h1k 5 (by decide) (by decide)
    rw [hS₁] at h1
    have h2 : Run prog 1 ⟨some .normP, false, st r p.reverse [] [] [] w⟩
        ⟨some .revP, decide (p.getLast? = some false),
          st r (normalizeNat p).reverse [] [] [] w⟩ := by
      apply Run.single
      rw [List.getLast?_eq_head?_reverse]
      cases h : p.reverse.head? <;>
        simp only [prog, Fin.isValue, TM2.stepAux, st, h, reduceCtorEq, decide_false,
          Option.some.injEq, Bool.decide_eq_false, id_eq, update_st, one_ne_zero, ↓reduceIte,
          Fin.reduceEq, cond_eq_ite, Bool.false_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          normalizeNat, List.getLast?_eq_head?_reverse]
      rename_i b
      cases b <;> simp [List.reverse_append]
    obtain ⟨v₃, S₃, h3, h31, h32, h3k⟩ := moveB_run (M := prog) (a := (1 : Fin 6)) (b := 2)
      (d := some) (g := id) (self := .revP) (next := .rowLoop) rfl (by decide)
      (normalizeNat p).reverse (normalizeNat p).reverse []
      (decide (p.getLast? = some false)) (st r (normalizeNat p).reverse [] [] [] w)
      (by simp [st]) rfl rfl
    have hS₃ : S₃ = st r [] (encodeNat (decodeNat p)) [] [] w := by
      funext k
      fin_cases k
      · exact h3k 0 (by decide) (by decide)
      · exact h31
      · simpa [st, normalizeNat_eq_encode_decode] using h32
      · exact h3k 3 (by decide) (by decide)
      · exact h3k 4 (by decide) (by decide)
      · exact h3k 5 (by decide) (by decide)
    rw [hS₃] at h3
    have hB : 0 + r.length ≤ x.length := by
      rw [he, List.length_append, length_delimit]; omega
    obtain ⟨v', S', h4⟩ := loop_run x.length w r (decodeNat p) 0 hB v₃
    have hcond : ((undelimitBlocks r).map (fun bs => decide (0 + bs.length = decodeNat p)) =
        some true) ↔ checkCount x = true := by
      simp only [checkCount, hu, Nat.zero_add]
      cases undelimitBlocks r <;> simp
    have htot := (((h1.trans h2).trans h3).le le_rfl).trans h4
    refine ⟨v', S', ?_⟩
    rw [← he] at htot
    simp only [hcond] at htot
    apply htot.mono
    have hnorm := length_normalizeNat_le p
    have hsize : (decodeNat p).size ≤ p.length + 1 := by
      rw [← MetaMathlibExt.BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
      exact hnorm
    have hxlen : x.length = 2 * p.length + 1 + r.length := by
      rw [he, List.length_append, length_delimit]
    simp only [List.length_reverse, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, pow_two]
    nlinarith

end CountCheck

/-! ### Machine 2: certificate matrix squareness and symmetry/asymmetry check -/

namespace MatrixCheck

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.FramedCNF

private def checkMatrix (w : List Bool) : Bool :=
  match decodeMat w with
  | none => false
  | some A => matOk A

private inductive Sym | sep | cell (m b : Bool)
  deriving DecidableEq

private instance instFintypeSym : Fintype Sym where
  elems := ⟨↑[Sym.sep, .cell false false, .cell false true, .cell true false, .cell true true],
    by decide⟩
  complete s := by cases s with | sep => decide | cell m b => cases m <;> cases b <;> decide

private inductive BoolK | unused | inp | buf | row
  deriving DecidableEq

private instance instFintypeBoolK : Fintype BoolK where
  elems := ⟨↑[BoolK.unused, .inp, .buf, .row], by decide⟩
  complete k := by cases k <;> decide

private inductive SymK | mat | top | top2 | nxt
  deriving DecidableEq

private instance instFintypeSymK : Fintype SymK where
  elems := ⟨↑[SymK.mat, .top, .top2, .nxt], by decide⟩
  complete k := by cases k <;> decide

private abbrev K := BoolK ⊕ SymK

private abbrev Γ : K → Type
  | .inl _ => Bool
  | .inr _ => Sym

private inductive Lab
  | parseNext | parseBlk | parseRevRow | pair | pair2 (m : Bool) | parseRev
  | peel | readTop | revTop | colLoop | colPop (mr br : Bool) | copyTail | nxtToMat
  | yes | no
  deriving DecidableEq

private instance instFintypeLab : Fintype Lab where
  elems := ⟨↑[Lab.parseNext, .parseBlk, .parseRevRow, .pair, .pair2 false, .pair2 true,
    .parseRev, .peel, .readTop, .revTop, .colLoop,
    .colPop false false, .colPop false true, .colPop true false, .colPop true true,
    .copyTail, .nxtToMat, .yes, .no], by decide⟩
  complete l := by
    cases l with
    | pair2 m => cases m <;> decide
    | colPop mr br => cases mr <;> cases br <;> decide
    | _ => decide

private def popSym (k : SymK) (onNone onSep : TM2.Stmt Γ Lab Bool)
    (onCell : Bool → Bool → TM2.Stmt Γ Lab Bool) : TM2.Stmt Γ Lab Bool :=
  .peek (.inr k) (fun _ o => o.isSome) <| .branch id
    (.peek (.inr k) (fun _ o => decide (o = some .sep)) <| .branch id
      (.pop (.inr k) (fun _ _ => false) onSep)
      (.peek (.inr k) (fun _ o => match o with | some (.cell m _) => m | _ => false) <| .branch id
        (.pop (.inr k) (fun _ o => match o with | some (.cell _ b) => b | _ => false) <| .branch id
          (onCell true true) (onCell true false))
        (.pop (.inr k) (fun _ o => match o with | some (.cell _ b) => b | _ => false) <| .branch id
          (onCell false true) (onCell false false))))
    onNone

private def moveSym (a b : SymK) (self next : Lab) : TM2.Stmt Γ Lab Bool :=
  popSym a (.goto fun _ => next)
    (.push (.inr b) (fun _ => .sep) (.goto fun _ => self))
    (fun m c => .push (.inr b) (fun _ => .cell m c) (.goto fun _ => self))

private def prog : Lab → TM2.Stmt Γ Lab Bool
  | .parseNext => .peek (.inl .inp) (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .parseBlk) (.goto fun _ => .parseRev)
  | .parseBlk => Block.read (.inl .inp) (.inl .buf) some id .parseBlk .parseRevRow .no
  | .parseRevRow => moveB (.inl .buf) (.inl .row) some id .parseRevRow .pair
  | .pair => .peek (.inl .row) (fun _ o => o.isSome) <| .branch id
      (.pop (.inl .row) (fun _ o => o.getD false) <| .goto fun m => .pair2 m)
      (.push (.inr .nxt) (fun _ => .sep) (.goto fun _ => .parseNext))
  | .pair2 m => .peek (.inl .row) (fun _ o => o.isSome) <| .branch id
      (.pop (.inl .row) (fun _ o => o.getD false) <|
        .push (.inr .nxt) (fun b => .cell m b) (.goto fun _ => .pair))
      (.goto fun _ => .no)
  | .parseRev => moveSym .nxt .mat .parseRev .peel
  | .peel => popSym .mat (.goto fun _ => .yes) (.goto fun _ => .no)
      (fun _ b0 => if b0 then .goto fun _ => .no else .goto fun _ => .readTop)
  | .readTop => popSym .mat (.goto fun _ => .no) (.goto fun _ => .revTop)
      (fun m b => .push (.inr .top) (fun _ => .cell m b) (.goto fun _ => .readTop))
  | .revTop => moveSym .top .top2 .revTop .colLoop
  | .colLoop => .peek (.inr .mat) (fun _ o => o.isSome) <| .branch id
      (popSym .top2 (.goto fun _ => .no) (.goto fun _ => .no)
        (fun mr br => .goto fun _ => .colPop mr br))
      (.peek (.inr .top2) (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => .nxtToMat) (.goto fun _ => .no))
  | .colPop mr br => popSym .mat (.goto fun _ => .no) (.goto fun _ => .no)
      (fun mc bc =>
        if cellOk (mr, br) (mc, bc) then .goto fun _ => .copyTail
        else .goto fun _ => .no)
  | .copyTail => popSym .mat (.goto fun _ => .no)
      (.push (.inr .nxt) (fun _ => .sep) (.goto fun _ => .colLoop))
      (fun m b => .push (.inr .nxt) (fun _ => .cell m b) (.goto fun _ => .copyTail))
  | .nxtToMat => moveSym .nxt .mat .nxtToMat .peel
  | .yes | .no => .halt

private def st (ux inp buf row : List Bool) (mat top top2 nxt : List Sym) : ∀ k, List (Γ k)
  | .inl .unused => ux
  | .inl .inp => inp
  | .inl .buf => buf
  | .inl .row => row
  | .inr .mat => mat
  | .inr .top => top
  | .inr .top2 => top2
  | .inr .nxt => nxt

private theorem stepAux_popSym_nil (k : SymK) (onNone onSep : TM2.Stmt Γ Lab Bool)
    (onCell : Bool → Bool → TM2.Stmt Γ Lab Bool) (v : Bool) (S : ∀ j, List (Γ j))
    (hk : S (.inr k) = []) :
    TM2.stepAux (popSym k onNone onSep onCell) v S = TM2.stepAux onNone false S := by
  simp [popSym, TM2.stepAux, hk]

private theorem stepAux_popSym_sep (k : SymK) (onNone onSep : TM2.Stmt Γ Lab Bool)
    (onCell : Bool → Bool → TM2.Stmt Γ Lab Bool) (v : Bool) (S : ∀ j, List (Γ j))
    (rest : List Sym) (hk : S (.inr k) = .sep :: rest) :
    TM2.stepAux (popSym k onNone onSep onCell) v S =
      TM2.stepAux onSep false (update S (.inr k) rest) := by
  simp [popSym, TM2.stepAux, hk]

private theorem stepAux_popSym_cell (k : SymK) (onNone onSep : TM2.Stmt Γ Lab Bool)
    (onCell : Bool → Bool → TM2.Stmt Γ Lab Bool) (v : Bool) (S : ∀ j, List (Γ j))
    (m b : Bool) (rest : List Sym) (hk : S (.inr k) = .cell m b :: rest) :
    TM2.stepAux (popSym k onNone onSep onCell) v S =
      TM2.stepAux (onCell m b) b (update S (.inr k) rest) := by
  cases m <;> cases b <;> simp [popSym, TM2.stepAux, hk]

private theorem moveSym_run {a b : SymK} {self next : Lab} (hM : prog self = moveSym a b self next)
    (hab : a ≠ b) (xs : List Sym) :
    ∀ (v : Bool) (S : ∀ j, List (Γ j)), S (.inr a) = xs →
      Run prog (xs.length + 1) ⟨some self, v, S⟩
        ⟨some next, false, update (update S (.inr a) []) (.inr b) (xs.reverse ++ S (.inr b))⟩ := by
  induction xs with
  | nil =>
    intro v S hS
    apply Run.single
    rw [hM, moveSym, stepAux_popSym_nil a _ _ _ v S hS]
    have h1 : update S (.inr a) [] = S := by rw [← hS, update_eq_self]
    simp [TM2.stepAux, h1]
  | cons x xs ih =>
    intro v S hS
    let S₁ := update (update S (.inr a) xs) (.inr b) (x :: S (.inr b))
    have hne : (Sum.inr a : K) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h)
    let v₁ : Bool := match x with | .sep => false | .cell _ c => c
    have hstep : TM2.step prog ⟨some self, v, S⟩ = some ⟨some self, v₁, S₁⟩ := by
      cases x with
      | sep =>
        simp [TM2.step, hM, moveSym, stepAux_popSym_sep a _ _ _ v S xs hS, TM2.stepAux,
          v₁, S₁, update_of_ne hne.symm]
      | cell m c =>
        simp [TM2.step, hM, moveSym, stepAux_popSym_cell a _ _ _ v S m c xs hS, TM2.stepAux,
          v₁, S₁, update_of_ne hne.symm]
    have hrest := ih v₁ S₁ (by simp [S₁, update_of_ne hne])
    have hfin : update (update S₁ (.inr a) []) (.inr b) (xs.reverse ++ S₁ (.inr b)) =
        update (update S (.inr a) []) (.inr b) ((x :: xs).reverse ++ S (.inr b)) := by
      funext k
      by_cases hkb : k = .inr b
      · subst hkb; simp [S₁, List.reverse_cons, List.append_assoc]
      by_cases hka : k = .inr a
      · subst hka; simp [hkb]
      simp [S₁, hkb, hka]
    rw [hfin] at hrest
    exact Run.head hstep hrest

private def symOfCell (c : Bool × Bool) : Sym := .cell c.1 c.2

private def encodeSymRow (r : List (Bool × Bool)) : List Sym :=
  r.map symOfCell ++ [.sep]

private def encodeSymMat (A : List (List (Bool × Bool))) : List Sym :=
  (A.map encodeSymRow).flatten

private theorem encodeSymMat_append_singleton (A : List (List (Bool × Bool)))
    (r : List (Bool × Bool)) :
    encodeSymMat (A ++ [r]) = encodeSymMat A ++ encodeSymRow r := by
  simp [encodeSymMat]

private theorem parseRow_run (ux inp : List Bool) (r : List Bool) (nxt : List Sym) (v : Bool) :
    match decodeRow r with
    | some cs =>
      Run prog (r.length + 1) ⟨some .pair, v, st ux inp [] r [] [] [] nxt⟩
        ⟨some .parseNext, false,
          st ux inp [] [] [] [] [] ((encodeSymRow cs).reverse ++ nxt)⟩
    | none =>
      ∃ v' S, RunLe prog (r.length + 1) ⟨some .pair, v, st ux inp [] r [] [] [] nxt⟩
        ⟨some .no, v', S⟩ := by
  cases r with
  | nil =>
    change Run prog 1 _ _
    apply Run.single
    simp only [prog, TM2.stepAux, st, List.head?_nil, Option.isSome_none, id_eq, Bool.cond_false,
      encodeSymRow, List.map_nil, List.nil_append, List.reverse_singleton, List.singleton_append,
      TM2.Cfg.mk.injEq, true_and]
    funext k; rcases k with k | k <;> cases k <;> rfl
  | cons m r =>
    cases r with
    | nil =>
      change ∃ v' S, RunLe prog 2 _ _
      have h1 : Run prog 1 ⟨some .pair, v, st ux inp [] [m] [] [] [] nxt⟩
          ⟨some (.pair2 m), m, st ux inp [] [] [] [] [] nxt⟩ := by
        apply Run.single
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, Option.getD_some, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
        funext k; rcases k with k | k <;> cases k <;> rfl
      have h2 : Run prog 1 ⟨some (.pair2 m), m, st ux inp [] [] [] [] [] nxt⟩
          ⟨some .no, false, st ux inp [] [] [] [] [] nxt⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, st]
      exact ⟨false, st ux inp [] [] [] [] [] nxt, (h1.trans h2).le le_rfl⟩
    | cons b r =>
      have h1 : Run prog 1 ⟨some .pair, v, st ux inp [] (m :: b :: r) [] [] [] nxt⟩
          ⟨some (.pair2 m), m, st ux inp [] (b :: r) [] [] [] nxt⟩ := by
        apply Run.single
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, Option.getD_some, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
        funext k; rcases k with k | k <;> cases k <;> rfl
      have h2 : Run prog 1 ⟨some (.pair2 m), m, st ux inp [] (b :: r) [] [] [] nxt⟩
          ⟨some .pair, b, st ux inp [] r [] [] [] (.cell m b :: nxt)⟩ := by
        apply Run.single
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, Option.getD_some, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
        funext k; rcases k with k | k <;> cases k <;> rfl
      have ih := parseRow_run ux inp r (.cell m b :: nxt) b
      simp only [decodeRow]
      cases hd : decodeRow r with
      | none =>
        simp only [hd, Option.map_none] at ih ⊢
        obtain ⟨v', S, hr⟩ := ih
        exact ⟨v', S, (((h1.trans h2).le le_rfl).trans hr).mono (by simp; omega)⟩
      | some cs =>
        simp only [hd, Option.map_some] at ih ⊢
        have he : (encodeSymRow cs).reverse ++ Sym.cell m b :: nxt =
            (encodeSymRow ((m, b) :: cs)).reverse ++ nxt := by
          simp [encodeSymRow, symOfCell, List.reverse_append, List.append_assoc]
        rw [he] at ih
        exact ((h1.trans h2).trans ih).of_eq (by simp; omega)
termination_by r.length

private theorem decodeMat_delimit (p r : List Bool) :
    decodeMat (delimit p ++ r) =
      (decodeRow p).bind fun cs => (decodeMat r).map (cs :: ·) := by
  unfold decodeMat
  rw [Cslib.Complexity.PolynomialEncoding.blocks_delimit]
  cases undelimitBlocks r with
  | none => cases decodeRow p <;> rfl
  | some bs =>
    simp only [Option.map_some, Option.bind_some, List.mapM_cons]
    cases decodeRow p <;> cases bs.mapM decodeRow <;> rfl

private theorem decodeRow_length_le {p : List Bool} {cs : List (Bool × Bool)}
    (h : decodeRow p = some cs) : cs.length ≤ p.length := by
  cases p with
  | nil =>
    simp only [decodeRow, Option.some.injEq] at h
    subst h
    simp
  | cons m p =>
    cases p with
    | nil => simp [decodeRow] at h
    | cons b p =>
      simp only [decodeRow, Option.map_eq_some_iff] at h
      obtain ⟨cs', hcs', rfl⟩ := h
      have ih := decodeRow_length_le hcs'
      simp only [List.length_cons]
      omega
termination_by p.length

private theorem parseLoop_run (ux : List Bool) (w : List Bool) (acc : List (List (Bool × Bool)))
    (v : Bool) :
    match decodeMat w with
    | some A =>
      ∃ v', RunLe prog (5 * w.length + (encodeSymMat acc).length + 4)
        ⟨some .parseNext, v, st ux w [] [] [] [] [] (encodeSymMat acc).reverse⟩
        ⟨some .peel, v', st ux [] [] [] (encodeSymMat (acc ++ A)) [] [] []⟩ ∧
        (encodeSymMat A).length ≤ w.length
    | none =>
      ∃ v' S, RunLe prog (5 * w.length + 4)
        ⟨some .parseNext, v, st ux w [] [] [] [] [] (encodeSymMat acc).reverse⟩
        ⟨some .no, v', S⟩ := by
  cases w with
  | nil =>
    have hnil : decodeMat [] = some [] := rfl
    simp only [hnil]
    have h1 : Run prog 1 ⟨some .parseNext, v, st ux [] [] [] [] [] [] (encodeSymMat acc).reverse⟩
        ⟨some .parseRev, false, st ux [] [] [] [] [] [] (encodeSymMat acc).reverse⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st])
    have h2 := moveSym_run (a := .nxt) (b := .mat) (self := .parseRev) (next := .peel)
      rfl (by decide) (encodeSymMat acc).reverse false
      (st ux [] [] [] [] [] [] (encodeSymMat acc).reverse) rfl
    have hS : update (update (st ux [] [] [] [] [] [] (encodeSymMat acc).reverse) (.inr .nxt) [])
        (.inr .mat) ((encodeSymMat acc).reverse.reverse ++ []) =
        st ux [] [] [] (encodeSymMat (acc ++ [])) [] [] [] := by
      funext k; rcases k with k | k <;> cases k <;> simp [st]
    simp only [st] at h2
    rw [hS] at h2
    refine ⟨false, (h1.trans h2).le (by simp; omega), by simp [encodeSymMat]⟩
  | cons b xs =>
    have h1 : Run prog 1
        ⟨some .parseNext, v, st ux (b :: xs) [] [] [] [] [] (encodeSymMat acc).reverse⟩
        ⟨some .parseBlk, true, st ux (b :: xs) [] [] [] [] [] (encodeSymMat acc).reverse⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st])
    cases hu : undelimit (b :: xs) with
    | none =>
      have hnone : decodeMat (b :: xs) = none := by
        unfold decodeMat undelimitBlocks
        simp [undelimitBlocksAux, hu]
      simp only [hnone]
      obtain ⟨v', S, h2⟩ := Block.run_none (M := prog) (a := .inl .inp) (b := .inl .buf)
        (d := some) (g := id) (self := .parseBlk) (good := .parseRevRow) (bad := .no)
        rfl (by decide) id (fun _ => rfl) (b :: xs) true
        (st ux (b :: xs) [] [] [] [] [] (encodeSymMat acc).reverse) (by simp [st]) hu
      exact ⟨v', S, ((h1.le le_rfl).trans h2).mono (by simp; omega)⟩
    | some pr =>
      obtain ⟨p, rest⟩ := pr
      have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      have hlen_lt : rest.length < (b :: xs).length := by
        have := congrArg List.length he
        simp only [List.length_cons, List.length_append, length_delimit] at this ⊢
        omega
      obtain ⟨S₁, h2, h2i, h2b, h2k⟩ := Block.run_delimit (M := prog) (a := .inl .inp)
        (b := .inl .buf) (d := some) (g := id) (self := .parseBlk) (good := .parseRevRow)
        (bad := .no) rfl (by decide) id (fun _ => rfl) p rest true
        (st ux (delimit p ++ rest) [] [] [] [] [] (encodeSymMat acc).reverse) (by simp [st])
      have hS₁ : S₁ = st ux rest p.reverse [] [] [] [] (encodeSymMat acc).reverse := by
        funext k
        rcases k with k | k <;> cases k
        · exact h2k (.inl .unused) (by decide) (by decide)
        · exact h2i
        · simpa [st] using h2b
        · exact h2k (.inl .row) (by decide) (by decide)
        · exact h2k (.inr .mat) (by decide) (by decide)
        · exact h2k (.inr .top) (by decide) (by decide)
        · exact h2k (.inr .top2) (by decide) (by decide)
        · exact h2k (.inr .nxt) (by decide) (by decide)
      rw [hS₁] at h2
      obtain ⟨v₃, S₃, h3, h3b, h3r, h3k⟩ := moveB_run (M := prog) (a := .inl .buf) (b := .inl .row)
        (d := some) (g := id) (self := .parseRevRow) (next := .pair) rfl (by decide)
        p.reverse p.reverse [] false (st ux rest p.reverse [] [] [] [] (encodeSymMat acc).reverse)
        (by simp [st]) rfl rfl
      have hS₃ : S₃ = st ux rest [] p [] [] [] (encodeSymMat acc).reverse := by
        funext k
        rcases k with k | k <;> cases k
        · exact h3k (.inl .unused) (by decide) (by decide)
        · exact h3k (.inl .inp) (by decide) (by decide)
        · exact h3b
        · simpa [st] using h3r
        · exact h3k (.inr .mat) (by decide) (by decide)
        · exact h3k (.inr .top) (by decide) (by decide)
        · exact h3k (.inr .top2) (by decide) (by decide)
        · exact h3k (.inr .nxt) (by decide) (by decide)
      rw [hS₃] at h3
      have h4 := parseRow_run ux rest p (encodeSymMat acc).reverse v₃
      have hdec : decodeMat (b :: xs) =
          (decodeRow p).bind fun cs => (decodeMat rest).map (cs :: ·) := by
        rw [he, decodeMat_delimit]
      have hblen : (b :: xs).length = 2 * p.length + 1 + rest.length := by
        rw [he, List.length_append, length_delimit]
      rw [he] at h1
      rw [hdec]
      cases hp : decodeRow p with
      | none =>
        simp only [hp, Option.bind_none] at h4 ⊢
        obtain ⟨v', S, h4⟩ := h4
        have htot := (((h1.trans h2).trans h3).le le_rfl).trans h4
        rw [← he] at htot
        exact ⟨v', S, htot.mono (by simp only [List.length_reverse]; omega)⟩
      | some cs =>
        simp only [hp, Option.bind_some] at h4 ⊢
        have hcat : (encodeSymRow cs).reverse ++ (encodeSymMat acc).reverse =
            (encodeSymMat (acc ++ [cs])).reverse := by
          rw [encodeSymMat_append_singleton, List.reverse_append]
        rw [hcat] at h4
        have ih := parseLoop_run ux rest (acc ++ [cs]) false
        cases hr : decodeMat rest with
        | none =>
          simp only [hr, Option.map_none] at ih ⊢
          obtain ⟨v', S, h5⟩ := ih
          have htot := ((((h1.trans h2).trans h3).trans h4).le le_rfl).trans h5
          rw [← he] at htot
          exact ⟨v', S, htot.mono (by simp only [List.length_reverse]; omega)⟩
        | some A =>
          simp only [hr, Option.map_some] at ih ⊢
          obtain ⟨v', h5, hlenA⟩ := ih
          have hacc : acc ++ [cs] ++ A = acc ++ (cs :: A) := by simp [List.append_assoc]
          rw [hacc] at h5
          have hcs := decodeRow_length_le hp
          have hrowlen : (encodeSymRow cs).length = cs.length + 1 := by simp [encodeSymRow]
          have htot := ((((h1.trans h2).trans h3).trans h4).le le_rfl).trans h5
          rw [← he] at htot
          refine ⟨v', htot.mono ?_, ?_⟩
          · rw [encodeSymMat_append_singleton, List.length_append, hrowlen]
            simp only [List.length_reverse]
            omega
          · simp only [encodeSymMat, List.map_cons, List.flatten_cons, List.length_append,
              encodeSymRow, List.length_map, List.length_singleton] at hlenA ⊢
            omega
termination_by w.length
decreasing_by
  exact hlen_lt

private theorem readTop_run (ux : List Bool) (r0' : List (Bool × Bool)) (rest top : List Sym)
    (v : Bool) :
    Run prog (r0'.length + 1)
      ⟨some .readTop, v, st ux [] [] [] (r0'.map symOfCell ++ .sep :: rest) top [] []⟩
      ⟨some .revTop, false, st ux [] [] [] rest ((r0'.map symOfCell).reverse ++ top) [] []⟩ := by
  induction r0' generalizing top v with
  | nil =>
    apply Run.single
    simp only [List.map_nil, List.nil_append, List.reverse_nil]
    rw [prog, stepAux_popSym_sep .mat _ _ _ v _ rest rfl]
    simp only [TM2.stepAux, TM2.Cfg.mk.injEq, true_and]
    funext k; rcases k with k | k <;> cases k <;> rfl
  | cons c r0' ih =>
    rcases c with ⟨m, b⟩
    have h1 : TM2.step prog
        ⟨some .readTop, v, st ux [] [] [] (.cell m b :: (r0'.map symOfCell ++ .sep :: rest))
          top [] []⟩ =
        some ⟨some .readTop, b, st ux [] [] [] (r0'.map symOfCell ++ .sep :: rest)
          (.cell m b :: top) [] []⟩ := by
      simp only [TM2.step, prog]
      rw [stepAux_popSym_cell .mat _ _ _ v _ m b _ rfl]
      simp only [TM2.stepAux, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext k; rcases k with k | k <;> cases k <;> rfl
    have h2 := ih (.cell m b :: top) b
    simpa [symOfCell, List.reverse_cons, List.append_assoc] using Run.head h1 h2

private theorem copyTail_run (ux : List Bool) (r' : List (Bool × Bool)) (rest top2 nxt : List Sym)
    (v : Bool) :
    Run prog (r'.length + 1)
      ⟨some .copyTail, v, st ux [] [] [] (r'.map symOfCell ++ .sep :: rest) [] top2 nxt⟩
      ⟨some .colLoop, false,
        st ux [] [] [] rest [] top2 ((encodeSymRow r').reverse ++ nxt)⟩ := by
  induction r' generalizing nxt v with
  | nil =>
    apply Run.single
    simp only [List.map_nil, List.nil_append, encodeSymRow, List.reverse_singleton,
      List.singleton_append]
    rw [prog, stepAux_popSym_sep .mat _ _ _ v _ rest rfl]
    simp only [TM2.stepAux, TM2.Cfg.mk.injEq, true_and]
    funext k; rcases k with k | k <;> cases k <;> rfl
  | cons c r' ih =>
    rcases c with ⟨m, b⟩
    have h1 : TM2.step prog
        ⟨some .copyTail, v, st ux [] [] [] (.cell m b :: (r'.map symOfCell ++ .sep :: rest))
          [] top2 nxt⟩ =
        some ⟨some .copyTail, b, st ux [] [] [] (r'.map symOfCell ++ .sep :: rest)
          [] top2 (.cell m b :: nxt)⟩ := by
      simp only [TM2.step, prog]
      rw [stepAux_popSym_cell .mat _ _ _ v _ m b _ rfl]
      simp only [TM2.stepAux, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext k; rcases k with k | k <;> cases k <;> rfl
    have h2 := ih (.cell m b :: nxt) b
    simpa [encodeSymRow, symOfCell, List.reverse_append, List.append_assoc] using Run.head h1 h2

private theorem colLoop_run (ux : List Bool) (r0' : List (Bool × Bool))
    (rs acc : List (List (Bool × Bool))) (v : Bool) :
    match peelRow r0' rs with
    | some rs' =>
      ∃ v', RunLe prog (2 * (encodeSymMat rs).length + 2)
        ⟨some .colLoop, v,
          st ux [] [] [] (encodeSymMat rs) [] (r0'.map symOfCell) (encodeSymMat acc).reverse⟩
        ⟨some .nxtToMat, v', st ux [] [] [] [] [] [] (encodeSymMat (acc ++ rs')).reverse⟩ ∧
        (encodeSymMat rs').length ≤ (encodeSymMat rs).length
    | none =>
      ∃ v' S, RunLe prog (2 * (encodeSymMat rs).length + 2)
        ⟨some .colLoop, v,
          st ux [] [] [] (encodeSymMat rs) [] (r0'.map symOfCell) (encodeSymMat acc).reverse⟩
        ⟨some .no, v', S⟩ := by
  induction rs generalizing r0' acc v with
  | nil =>
    cases r0' with
    | nil =>
      simp only [peelRow, List.isEmpty_nil, ↓reduceIte, List.append_nil]
      refine ⟨true, (Run.single ?_).le (by simp), le_rfl⟩
      simp [prog, TM2.stepAux, st, encodeSymMat]
    | cons c0 r0'' =>
      simp only [peelRow, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      refine ⟨false, st ux [] [] [] [] [] ((c0 :: r0'').map symOfCell) (encodeSymMat acc).reverse,
        (Run.single ?_).le (by simp)⟩
      simp [prog, TM2.stepAux, st, encodeSymMat]
  | cons r rs ih =>
    have hmat_ne : (encodeSymMat (r :: rs)).head?.isSome = true := by
      cases r <;> simp [encodeSymMat, encodeSymRow]
    cases r0' with
    | nil =>
      simp only [peelRow]
      refine ⟨false, st ux [] [] [] (encodeSymMat (r :: rs)) [] [] (encodeSymMat acc).reverse,
        (Run.single ?_).le (by simp)⟩
      simp only [prog, TM2.stepAux, st, hmat_ne, id_eq, Bool.cond_true]
      rw [stepAux_popSym_nil .top2 _ _ _ true _ rfl]
      rfl
    | cons c0 r0'' =>
      rcases c0 with ⟨mr, br⟩
      have h1 : Run prog 1
          ⟨some .colLoop, v,
            st ux [] [] [] (encodeSymMat (r :: rs)) []
              (.cell mr br :: r0''.map symOfCell) (encodeSymMat acc).reverse⟩
          ⟨some (.colPop mr br), br,
            st ux [] [] [] (encodeSymMat (r :: rs)) []
              (r0''.map symOfCell) (encodeSymMat acc).reverse⟩ := by
        apply Run.single
        simp only [prog, TM2.stepAux, st, hmat_ne, id_eq, Bool.cond_true]
        rw [stepAux_popSym_cell .top2 _ _ _ true _ mr br _ rfl]
        simp only [TM2.stepAux, TM2.Cfg.mk.injEq, true_and]
        funext k; rcases k with k | k <;> cases k <;> rfl
      cases r with
      | nil =>
        simp only [peelRow]
        have h2 : Run prog 1
            ⟨some (.colPop mr br), br,
              st ux [] [] [] (.sep :: encodeSymMat rs) []
                (r0''.map symOfCell) (encodeSymMat acc).reverse⟩
            ⟨some .no, false,
              st ux [] [] [] (encodeSymMat rs) []
                (r0''.map symOfCell) (encodeSymMat acc).reverse⟩ := by
          apply Run.single
          rw [prog, stepAux_popSym_sep .mat _ _ _ br _ (encodeSymMat rs) rfl]
          simp only [TM2.stepAux, TM2.Cfg.mk.injEq, true_and]
          funext k; rcases k with k | k <;> cases k <;> rfl
        have hms : encodeSymMat ([] :: rs) = .sep :: encodeSymMat rs := by
          simp [encodeSymMat, encodeSymRow]
        rw [hms] at h1 ⊢
        exact ⟨false, _, (h1.trans h2).le (by simp)⟩
      | cons c r' =>
        rcases c with ⟨mc, bc⟩
        have hms : encodeSymMat (((mc, bc) :: r') :: rs) =
            .cell mc bc :: (r'.map symOfCell ++ .sep :: encodeSymMat rs) := by
          simp [encodeSymMat, encodeSymRow, symOfCell]
        simp only [peelRow]
        by_cases hok : cellOk (mr, br) (mc, bc) = true
        · simp only [hok, ↓reduceIte]
          have h2 : Run prog 1
              ⟨some (.colPop mr br), br,
                st ux [] [] [] (.cell mc bc :: (r'.map symOfCell ++ .sep :: encodeSymMat rs)) []
                  (r0''.map symOfCell) (encodeSymMat acc).reverse⟩
              ⟨some .copyTail, bc,
                st ux [] [] [] (r'.map symOfCell ++ .sep :: encodeSymMat rs) []
                  (r0''.map symOfCell) (encodeSymMat acc).reverse⟩ := by
            apply Run.single
            rw [prog, stepAux_popSym_cell .mat _ _ _ br _ mc bc _ rfl]
            simp only [hok, ↓reduceIte, TM2.stepAux, TM2.Cfg.mk.injEq, true_and]
            funext k; rcases k with k | k <;> cases k <;> rfl
          have h3 := copyTail_run ux r' (encodeSymMat rs) (r0''.map symOfCell)
            (encodeSymMat acc).reverse bc
          have hcat : (encodeSymRow r').reverse ++ (encodeSymMat acc).reverse =
              (encodeSymMat (acc ++ [r'])).reverse := by
            rw [encodeSymMat_append_singleton, List.reverse_append]
          rw [hcat] at h3
          have h4 := ih r0'' (acc ++ [r']) false
          rw [hms] at h1 ⊢
          cases hp : peelRow r0'' rs with
          | none =>
            simp only [hp, Option.map_none] at h4 ⊢
            obtain ⟨v', S, h4⟩ := h4
            refine ⟨v', S, ((((h1.trans h2).trans h3).le le_rfl).trans h4).mono ?_⟩
            simp only [List.length_cons, List.length_append, List.length_map]
            omega
          | some tl =>
            simp only [hp, Option.map_some] at h4 ⊢
            obtain ⟨v', h4, hlen⟩ := h4
            have hacc : acc ++ [r'] ++ tl = acc ++ (r' :: tl) := by simp [List.append_assoc]
            rw [hacc] at h4
            refine ⟨v', ((((h1.trans h2).trans h3).le le_rfl).trans h4).mono ?_, ?_⟩
            · simp only [List.length_cons, List.length_append, List.length_map]
              omega
            · simp only [encodeSymMat, List.map_cons, List.flatten_cons, List.length_append,
                encodeSymRow, List.length_cons, List.length_map, List.length_nil] at hlen ⊢
              omega
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]
          have h2 : Run prog 1
              ⟨some (.colPop mr br), br,
                st ux [] [] [] (.cell mc bc :: (r'.map symOfCell ++ .sep :: encodeSymMat rs)) []
                  (r0''.map symOfCell) (encodeSymMat acc).reverse⟩
              ⟨some .no, bc,
                st ux [] [] [] (r'.map symOfCell ++ .sep :: encodeSymMat rs) []
                  (r0''.map symOfCell) (encodeSymMat acc).reverse⟩ := by
            apply Run.single
            rw [prog, stepAux_popSym_cell .mat _ _ _ br _ mc bc _ rfl]
            simp only [hok, Bool.false_eq_true, ↓reduceIte, TM2.stepAux, TM2.Cfg.mk.injEq,
              true_and]
            funext k; rcases k with k | k <;> cases k <;> rfl
          rw [hms] at h1 ⊢
          exact ⟨bc, _, (h1.trans h2).le (by simp)⟩

private theorem peel_run (ux : List Bool) (A : List (List (Bool × Bool))) (v : Bool) :
    ∃ v' S, RunLe prog ((A.length + 1) * (4 * (encodeSymMat A).length + 6))
      ⟨some .peel, v, st ux [] [] [] (encodeSymMat A) [] [] []⟩
      ⟨some (if matOk A then .yes else .no), v', S⟩ := by
  induction hn : A.length generalizing A v with
  | zero =>
    obtain rfl : A = [] := List.eq_nil_of_length_eq_zero hn
    refine ⟨false, st ux [] [] [] [] [] [] [], (Run.single ?_).le (by simp)⟩
    rw [prog, stepAux_popSym_nil .mat _ _ _ v _ rfl]
    simp [encodeSymMat, matOk, TM2.stepAux]
  | succ k ih =>
    cases A with
    | nil => simp at hn
    | cons r0 rs =>
      have hk : rs.length = k := by simpa using hn
      cases r0 with
      | nil =>
        have hms : encodeSymMat ([] :: rs) = .sep :: encodeSymMat rs := by
          simp [encodeSymMat, encodeSymRow]
        refine ⟨false, st ux [] [] [] (encodeSymMat rs) [] [] [],
          (Run.single ?_).le (by nlinarith)⟩
        rw [hms, prog, stepAux_popSym_sep .mat _ _ _ v _ (encodeSymMat rs) rfl]
        simp only [matOk, Bool.false_eq_true, ↓reduceIte, TM2.stepAux, TM2.Cfg.mk.injEq, true_and]
        funext j; rcases j with j | j <;> cases j <;> rfl
      | cons c0 r0' =>
        rcases c0 with ⟨m0, b0⟩
        have hms : encodeSymMat (((m0, b0) :: r0') :: rs) =
            .cell m0 b0 :: (r0'.map symOfCell ++ .sep :: encodeSymMat rs) := by
          simp [encodeSymMat, encodeSymRow, symOfCell]
        cases b0 with
        | true =>
          have h00 : cellOk (m0, true) (m0, true) = false := by simp [cellOk]
          refine ⟨true, st ux [] [] [] (r0'.map symOfCell ++ .sep :: encodeSymMat rs) [] [] [],
            (Run.single ?_).le (by nlinarith)⟩
          rw [hms, prog, stepAux_popSym_cell .mat _ _ _ v _ m0 true _ rfl]
          simp only [matOk, h00, Bool.false_eq_true, ↓reduceIte, TM2.stepAux, TM2.Cfg.mk.injEq,
            true_and]
          funext j; rcases j with j | j <;> cases j <;> rfl
        | false =>
          have h00 : cellOk (m0, false) (m0, false) = true := by simp [cellOk]
          have h1 : Run prog 1
              ⟨some .peel, v,
                st ux [] [] [] (.cell m0 false :: (r0'.map symOfCell ++ .sep :: encodeSymMat rs))
                  [] [] []⟩
              ⟨some .readTop, false,
                st ux [] [] [] (r0'.map symOfCell ++ .sep :: encodeSymMat rs) [] [] []⟩ := by
            apply Run.single
            rw [prog, stepAux_popSym_cell .mat _ _ _ v _ m0 false _ rfl]
            simp only [Bool.false_eq_true, ↓reduceIte, TM2.stepAux, TM2.Cfg.mk.injEq, true_and]
            funext j; rcases j with j | j <;> cases j <;> rfl
          have h2 := readTop_run ux r0' (encodeSymMat rs) [] false
          simp only [List.append_nil] at h2
          have h3 := moveSym_run (a := .top) (b := .top2) (self := .revTop) (next := .colLoop)
            rfl (by decide) (r0'.map symOfCell).reverse false
            (st ux [] [] [] (encodeSymMat rs) (r0'.map symOfCell).reverse [] []) rfl
          have hS₃ : update (update (st ux [] [] [] (encodeSymMat rs) (r0'.map symOfCell).reverse
              [] []) (.inr .top) []) (.inr .top2) ((r0'.map symOfCell).reverse.reverse ++ []) =
              st ux [] [] [] (encodeSymMat rs) [] (r0'.map symOfCell) [] := by
            funext j; rcases j with j | j <;> cases j <;> simp [st]
          simp only [st] at h3
          rw [hS₃] at h3
          have h4 := colLoop_run ux r0' rs [] false
          rw [hms]
          unfold matOk
          simp only [h00, ↓reduceIte]
          cases hp : peelRow r0' rs with
          | none =>
            simp only [hp] at h4 ⊢
            obtain ⟨v', S, h4⟩ := h4
            refine ⟨v', S, ((((h1.trans h2).trans h3).le le_rfl).trans h4).mono ?_⟩
            simp only [List.length_cons, List.length_append, List.length_map, List.length_reverse]
            nlinarith
          | some rs' =>
            simp only [hp, List.nil_append] at h4 ⊢
            obtain ⟨v₄, h4, hlen'⟩ := h4
            have h5 := moveSym_run (a := .nxt) (b := .mat) (self := .nxtToMat) (next := .peel)
              rfl (by decide) (encodeSymMat rs').reverse v₄
              (st ux [] [] [] [] [] [] (encodeSymMat rs').reverse) rfl
            have hS₅ : update (update (st ux [] [] [] [] [] [] (encodeSymMat rs').reverse)
                (.inr .nxt) []) (.inr .mat) ((encodeSymMat rs').reverse.reverse ++ []) =
                st ux [] [] [] (encodeSymMat rs') [] [] [] := by
              funext j; rcases j with j | j <;> cases j <;> simp [st]
            simp only [st] at h5
            rw [hS₅] at h5
            have hrs'_len : rs'.length = k := (peelRow_length hp).trans hk
            obtain ⟨v', S', h6⟩ := ih rs' false hrs'_len
            refine ⟨v', S', (((((h1.trans h2).trans h3).le le_rfl).trans h4).trans
              (h5.le le_rfl)).trans h6 |>.mono ?_⟩
            simp only [List.length_cons, List.length_append, List.length_map, List.length_reverse]
            nlinarith

private abbrev comp : Cslib.Complexity.Host.Comp where
  K := K
  Γ := Γ
  finΓ
    | .inl _ => inferInstanceAs (Fintype Bool)
    | .inr _ => instFintypeSym
  L := Lab
  prog := prog
  ks := [.inl .unused, .inl .inp, .inl .buf, .inl .row,
         .inr .mat, .inr .top, .inr .top2, .inr .nxt]
  ks_nodup := by decide
  mem_ks k := by rcases k with k | k <;> cases k <;> decide

private theorem polyCheckMatrix : MetaMathlibExt.ComplexityTheory.IsPolyTime
    (fun q : List Bool × List Bool => checkMatrix q.2) := by
  apply Cslib.Complexity.Host.isPolyTime_verifier (c := comp)
    (cX := (.inl .unused : K)) (cW := .inl .inp) (gX := id) (gW := id)
    (start := .parseNext) (yes := .yes) (no := .no) (fun _ w => checkMatrix w)
    (Polynomial.C 20 * (Polynomial.X + 1) ^ 2) (by decide) (by decide) rfl rfl
  intro x w
  have hi : update (update (fun k : K => ([] : List (Γ k))) (.inl .unused) (x.map id))
      (.inl .inp) (w.map id) = st x w [] [] [] [] [] [] := by
    funext k; rcases k with k | k <;> cases k <;> simp [st]
  rw [hi]
  have h1 := parseLoop_run x w [] false
  cases hd : decodeMat w with
  | none =>
    simp only [hd] at h1
    obtain ⟨v', S, h1⟩ := h1
    refine ⟨v', S, ?_⟩
    simp only [checkMatrix, hd, Bool.false_eq_true, ↓reduceIte]
    exact h1.mono (by
      simp only [Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, pow_two]
      nlinarith)
  | some A =>
    simp only [hd, List.nil_append] at h1
    obtain ⟨v₁, h1, hlenA⟩ := h1
    obtain ⟨v', S', h2⟩ := peel_run x A v₁
    have hAlen : A.length ≤ (encodeSymMat A).length := by
      clear h1 h2 hlenA hd
      induction A with
      | nil => simp
      | cons r rs ih =>
        have hstep : (encodeSymMat (r :: rs)).length =
            (encodeSymRow r).length + (encodeSymMat rs).length := by
          simp [encodeSymMat]
        have hr : (encodeSymRow r).length = r.length + 1 := by simp [encodeSymRow]
        simp only [List.length_cons, hstep, hr]
        omega
    refine ⟨v', S', ?_⟩
    simp only [checkMatrix, hd]
    have hmul : (A.length + 1) * (4 * (encodeSymMat A).length + 6) ≤
        (w.length + 1) * (4 * w.length + 6) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact (h1.trans h2).mono (by
      simp only [encodeSymMat, List.map_nil, List.flatten_nil, List.length_nil,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, pow_two] at hmul ⊢
      nlinarith)

end MatrixCheck

/-! ### Machine 3: row-by-row partner extraction and rank comparison -/

namespace RowCheck

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Embedding Cslib.Complexity.FramedCNF Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal Computability

private def checkRows (rowsRaw w : List Bool) : Bool :=
  match bitDecode (α := List (List ℕ)) rowsRaw, decodeMat w with
  | some rows, some A => rowsOk 0 rows A
  | _, _ => false

private inductive K
  | xRem | wRem | buf | row1 | row2 | w1 | w2 | diag | diag2 | rstar | cur | rcmp
  deriving DecidableEq

private instance instFintypeK : Fintype K where
  elems := ⟨↑[K.xRem, .wRem, .buf, .row1, .row2, .w1, .w2, .diag, .diag2, .rstar, .cur, .rcmp],
    by decide⟩
  complete k := by cases k <;> decide

private inductive Lab
  | rowLoop | readX | revX | readW | revW
  | p1 (found selfM pastD : Bool)
  | p1PopB (found selfM pastD m : Bool)
  | p1Skip (found selfM pastD : Bool)
  | p1ReadSave (selfM pastD : Bool)
  | p1Norm (selfM pastD : Bool)
  | p1RevRstar (selfM pastD : Bool)
  | p1Rest (selfM : Bool)
  | p2 (selfM pastD : Bool)
  | p2PopB (selfM pastD : Bool)
  | p2Skip (selfM pastD : Bool)
  | p2ReadCur (pastD : Bool)
  | p2NormCur (pastD : Bool)
  | p2RevCur (pastD : Bool)
  | p2CopyR1 (pastD : Bool)
  | p2CopyR2 (pastD : Bool)
  | p2Cmp (pastD : Bool) (s : Ordering)
  | drainRstar | p2NextDiag | p2PushDiag | yes | no
  deriving DecidableEq

private def ordToFin : Ordering → Fin 3
  | .lt => 0 | .eq => 1 | .gt => 2

private def finToOrd : Fin 3 → Ordering
  | 0 => .lt | 1 => .eq | _ => .gt

private def Lab.equiv :
    Lab ≃ Fin 10 ⊕ (Bool × Bool × Bool × Bool) ⊕ (Bool × Bool × Bool × Bool) ⊕
      (Fin 6 × Bool × Bool) ⊕ (Fin 6 × Bool) ⊕ (Bool × Fin 3) where
  toFun
    | .rowLoop => .inl 0
    | .readX => .inl 1
    | .revX => .inl 2
    | .readW => .inl 3
    | .revW => .inl 4
    | .drainRstar => .inl 5
    | .p2NextDiag => .inl 6
    | .p2PushDiag => .inl 7
    | .yes => .inl 8
    | .no => .inl 9
    | .p1 f s p => .inr (.inl (false, f, s, p))
    | .p1Skip f s p => .inr (.inl (true, f, s, p))
    | .p1PopB f s p m => .inr (.inr (.inl (f, s, p, m)))
    | .p1ReadSave s p => .inr (.inr (.inr (.inl (0, s, p))))
    | .p1Norm s p => .inr (.inr (.inr (.inl (1, s, p))))
    | .p1RevRstar s p => .inr (.inr (.inr (.inl (2, s, p))))
    | .p2 s p => .inr (.inr (.inr (.inl (3, s, p))))
    | .p2PopB s p => .inr (.inr (.inr (.inl (4, s, p))))
    | .p2Skip s p => .inr (.inr (.inr (.inl (5, s, p))))
    | .p1Rest s => .inr (.inr (.inr (.inr (.inl (0, s)))))
    | .p2ReadCur p => .inr (.inr (.inr (.inr (.inl (1, p)))))
    | .p2NormCur p => .inr (.inr (.inr (.inr (.inl (2, p)))))
    | .p2RevCur p => .inr (.inr (.inr (.inr (.inl (3, p)))))
    | .p2CopyR1 p => .inr (.inr (.inr (.inr (.inl (4, p)))))
    | .p2CopyR2 p => .inr (.inr (.inr (.inr (.inl (5, p)))))
    | .p2Cmp p s => .inr (.inr (.inr (.inr (.inr (p, ordToFin s)))))
  invFun
    | .inl 0 => .rowLoop
    | .inl 1 => .readX
    | .inl 2 => .revX
    | .inl 3 => .readW
    | .inl 4 => .revW
    | .inl 5 => .drainRstar
    | .inl 6 => .p2NextDiag
    | .inl 7 => .p2PushDiag
    | .inl 8 => .yes
    | .inl _ => .no
    | .inr (.inl (false, f, s, p)) => .p1 f s p
    | .inr (.inl (true, f, s, p)) => .p1Skip f s p
    | .inr (.inr (.inl (f, s, p, m))) => .p1PopB f s p m
    | .inr (.inr (.inr (.inl (0, s, p)))) => .p1ReadSave s p
    | .inr (.inr (.inr (.inl (1, s, p)))) => .p1Norm s p
    | .inr (.inr (.inr (.inl (2, s, p)))) => .p1RevRstar s p
    | .inr (.inr (.inr (.inl (3, s, p)))) => .p2 s p
    | .inr (.inr (.inr (.inl (4, s, p)))) => .p2PopB s p
    | .inr (.inr (.inr (.inl (_, s, p)))) => .p2Skip s p
    | .inr (.inr (.inr (.inr (.inl (0, s))))) => .p1Rest s
    | .inr (.inr (.inr (.inr (.inl (1, p))))) => .p2ReadCur p
    | .inr (.inr (.inr (.inr (.inl (2, p))))) => .p2NormCur p
    | .inr (.inr (.inr (.inr (.inl (3, p))))) => .p2RevCur p
    | .inr (.inr (.inr (.inr (.inl (4, p))))) => .p2CopyR1 p
    | .inr (.inr (.inr (.inr (.inl (_, p))))) => .p2CopyR2 p
    | .inr (.inr (.inr (.inr (.inr (p, s))))) => .p2Cmp p (finToOrd s)
  left_inv l := by cases l with | p2Cmp p s => cases s <;> rfl | _ => rfl
  right_inv x := by
    rcases x with a | ⟨a, f, s, p⟩ | ⟨f, s, p, m⟩ | ⟨a, s, p⟩ | ⟨a, p⟩ | ⟨p, s⟩
    · fin_cases a <;> rfl
    · cases a <;> rfl
    · rfl
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl
    · fin_cases s <;> rfl

private instance instFintypeLab : Fintype Lab := Fintype.ofEquiv _ Lab.equiv.symm

private def boEmb : SEmb (fun _ : BinaryOrder.K => Bool) (fun _ : K => Bool) where
  e
    | .a => .cur
    | .b => .rcmp
  inj := by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> first | rfl | cases h
  ι _ := Equiv.refl Bool

private def boPhi (pastD : Bool) : BinaryOrder.Lab → Lab
  | .scan s => .p2Cmp pastD s
  | .done .lt => .no
  | .done .eq => .p2 false pastD
  | .done .gt => .p2 false pastD

private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .rowLoop => .peek .xRem (fun _ o => o.isSome) <| .branch id
      (.peek .wRem (fun _ o => o.isSome) <| .branch id
        (.goto fun _ => .readX) (.goto fun _ => .no))
      (.peek .wRem (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => .yes) (.goto fun _ => .no))
  | .readX => Block.read .xRem .buf some id .readX .revX .no
  | .revX => splitB .buf .row1 .row2 some id id .revX .readW
  | .readW => Block.read .wRem .buf some id .readW .revW .no
  | .revW => splitB .buf .w1 .w2 some id id .revW (.p1 false false false)
  | .p1 found selfM pastD => .peek .row1 (fun _ o => o.isSome) <| .branch id
      (.peek .w1 (fun _ o => o.isSome) <| .branch id
        (.pop .w1 (fun _ o => o.getD false) <| .goto fun m => .p1PopB found selfM pastD m)
        (.goto fun _ => .no))
      (.peek .w1 (fun _ o => o.isNone) <| .branch id
        (if found then .goto fun _ => .p1Rest selfM else .goto fun _ => .no)
        (.goto fun _ => .no))
  | .p1PopB found selfM pastD m => .peek .w1 (fun _ o => o.isSome) <| .branch id
      (.pop .w1 (fun _ _ => false) <|
        if m && found then .goto fun _ => .no
        else .peek .diag (fun _ o => o.isSome) <| .branch id
          (.pop .diag (fun _ _ => false) <| .push .diag2 (fun _ => true) <|
            if m then .goto fun _ => .p1ReadSave false pastD
            else .goto fun _ => .p1Skip found selfM pastD)
          (if m then .goto fun _ => .p1ReadSave (!pastD) true
           else .goto fun _ => .p1Skip found selfM true))
      (.goto fun _ => .no)
  | .p1Skip found selfM pastD =>
      TMHelpers.skipBlock .row1 some (.p1Skip found selfM pastD) (.p1 found selfM pastD) .no
  | .p1ReadSave selfM pastD =>
      Block.read .row1 .buf some id (.p1ReadSave selfM pastD) (.p1Norm selfM pastD) .no
  | .p1Norm selfM pastD => .peek .buf (fun _ o => decide (o = some false)) <| .branch id
      (.push .buf (fun _ => true) (.goto fun _ => .p1RevRstar selfM pastD))
      (.goto fun _ => .p1RevRstar selfM pastD)
  | .p1RevRstar selfM pastD =>
      moveB .buf .rstar some id (.p1RevRstar selfM pastD) (.p1 true selfM pastD)
  | .p1Rest selfM => moveB .diag2 .diag some id (.p1Rest selfM) (.p2 selfM false)
  | .p2 selfM pastD => .peek .row2 (fun _ o => o.isSome) <| .branch id
      (.peek .w2 (fun _ o => o.isSome) <| .branch id
        (.pop .w2 (fun _ _ => false) <| .goto fun _ => .p2PopB selfM pastD)
        (.goto fun _ => .no))
      (.peek .w2 (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => .drainRstar) (.goto fun _ => .no))
  | .p2PopB selfM pastD => .peek .w2 (fun _ o => o.isSome) <| .branch id
      (.pop .w2 (fun _ o => o.getD false) <| .branch id
        (.peek .diag (fun _ o => o.isSome) <| .branch id
          (.pop .diag (fun _ _ => false) <| .push .diag2 (fun _ => true) <|
            .goto fun _ => .p2Skip selfM pastD)
          (.goto fun _ => .p2Skip selfM true))
        (.peek .diag (fun _ o => o.isSome) <| .branch id
          (.pop .diag (fun _ _ => false) <| .push .diag2 (fun _ => true) <|
            if selfM then .goto fun _ => .no else .goto fun _ => .p2ReadCur pastD)
          (if !pastD then .goto fun _ => .p2Skip selfM true
           else if selfM then .goto fun _ => .no else .goto fun _ => .p2ReadCur true)))
      (.goto fun _ => .no)
  | .p2Skip selfM pastD =>
      TMHelpers.skipBlock .row2 some (.p2Skip selfM pastD) (.p2 selfM pastD) .no
  | .p2ReadCur pastD =>
      Block.read .row2 .buf some id (.p2ReadCur pastD) (.p2NormCur pastD) .no
  | .p2NormCur pastD => .peek .buf (fun _ o => decide (o = some false)) <| .branch id
      (.push .buf (fun _ => true) (.goto fun _ => .p2RevCur pastD))
      (.goto fun _ => .p2RevCur pastD)
  | .p2RevCur pastD => moveB .buf .cur some id (.p2RevCur pastD) (.p2CopyR1 pastD)
  | .p2CopyR1 pastD => moveB .rstar .buf some id (.p2CopyR1 pastD) (.p2CopyR2 pastD)
  | .p2CopyR2 pastD => splitB .buf .rstar .rcmp some id id (.p2CopyR2 pastD) (.p2Cmp pastD .eq)
  | .p2Cmp pastD s => mapS boEmb (boPhi pastD) (BinaryOrder.prog (.scan s))
  | .drainRstar => .peek .rstar (fun _ o => o.isSome) <| .branch id
      (.pop .rstar (fun _ _ => false) (.goto fun _ => .drainRstar))
      (.goto fun _ => .p2NextDiag)
  | .p2NextDiag => moveB .diag2 .diag some id .p2NextDiag .p2PushDiag
  | .p2PushDiag => .push .diag (fun _ => true) (.goto fun _ => .rowLoop)
  | .yes | .no => .halt

private def st (xRem wRem buf row1 row2 w1 w2 diag diag2 rstar cur rcmp : List Bool) :
    K → List Bool
  | .xRem => xRem | .wRem => wRem | .buf => buf | .row1 => row1
  | .row2 => row2 | .w1 => w1 | .w2 => w2 | .diag => diag
  | .diag2 => diag2 | .rstar => rstar | .cur => cur | .rcmp => rcmp

private theorem bo_embeds (pastD : Bool) : Embeds boEmb (boPhi pastD) BinaryOrder.prog prog := by
  intro l
  cases l with
  | scan s => left; rfl
  | done s => right; rfl

private theorem bo_run (pastD : Bool) (a b : ℕ) (v : Bool) (S : K → List Bool)
    (hcur : S .cur = encodeNat a) (hrcmp : S .rcmp = encodeNat b) :
    ∃ v', RunLe prog (a.size + b.size + 1) ⟨some (.p2Cmp pastD .eq), v, S⟩
      ⟨some (if a < b then .no else .p2 false pastD), v',
        update (update S .cur []) .rcmp []⟩ := by
  obtain ⟨v', hr⟩ := BinaryOrder.run_encodeNat a b v
  have hag : Agree boEmb (BinaryOrder.st (encodeNat a) (encodeNat b)) S := by
    intro k; cases k <;> simp [boEmb, BinaryOrder.st, hcur, hrcmp]
  obtain ⟨S', hr', hag', hfr⟩ := runLe_embed (boPhi pastD) (bo_embeds pastD) hr hag
  have hS' : S' = update (update S .cur []) .rcmp [] := by
    funext k
    by_cases h1 : k = .cur
    · subst h1; simpa [boEmb, BinaryOrder.st] using hag' .a
    by_cases h2 : k = .rcmp
    · subst h2; simpa [boEmb, BinaryOrder.st] using hag' .b
    have hk : ∀ j : BinaryOrder.K, boEmb.e j ≠ k := by
      intro j; cases j <;> simp [boEmb, Ne.symm, h1, h2]
    simpa [h1, h2] using hfr k hk
  have hlab : boPhi pastD (.done (compare a b)) = if a < b then .no else .p2 false pastD := by
    rcases lt_trichotomy a b with h | rfl | h
    · rw [Nat.compare_eq_lt.mpr h]; simp [boPhi, h]
    · rw [Nat.compare_eq_eq.mpr rfl]; simp [boPhi]
    · rw [Nat.compare_eq_gt.mpr h]; simp [boPhi, Nat.not_lt.mpr h.le]
  rw [hS', hlab] at hr'
  exact ⟨v', hr'⟩

private def pass1Check (d : ℕ) (past : Bool) (acc : Option (Bool × ℕ)) (r1 ww1 : List Bool) :
    Option (Bool × ℕ) :=
  match bitDecode (α := List ℕ) r1, decodeRow ww1 with
  | some rs, some cs => pass1Aux d past acc rs cs
  | _, _ => none

private theorem bitDecode_list_nat_nil_iff (x : List Bool) :
    bitDecode (α := List ℕ) x = some [] ↔ x = [] := by
  constructor
  · intro h
    rw [decode_list_nat] at h
    obtain ⟨bs, hb, hm⟩ := Option.map_eq_some_iff.mp h
    have hbs : bs = [] := List.eq_nil_of_map_eq_nil hm
    subst hbs
    exact blocks_decode_sound hb
  · rintro rfl; rfl

private theorem p1PopB_step_false (xRem wRem r1 row2 ww1 w2 rstar : List Bool)
    (d d2 : ℕ) (found selfM past : Bool) (b : Bool) :
    Run prog 1
      ⟨some (.p1PopB found selfM past false), false,
        st xRem wRem [] r1 row2 (b :: ww1) w2 (List.replicate d true)
          (List.replicate d2 true) rstar [] []⟩
      ⟨some (.p1Skip found selfM (past || (d == 0))), false,
        st xRem wRem [] r1 row2 ww1 w2 (List.replicate (d - 1) true)
          (List.replicate (if d = 0 then d2 else d2 + 1) true) rstar [] []⟩ := by
  apply Run.single
  cases d with
  | zero =>
    simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
      update_of_ne, List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.cond_false,
      Nat.zero_sub, beq_self_eq_true, Bool.or_true, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
    funext k; cases k <;> rfl
  | succ d0 =>
    have h0 : (d0 + 1 == 0) = false := rfl
    simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
      update_of_ne, List.replicate_succ, Nat.add_sub_cancel, Nat.succ_ne_zero, h0,
      Bool.or_false, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
    funext k; cases k <;> rfl

private theorem p1PopB_step_true (xRem wRem r1 row2 ww1 w2 rstar : List Bool)
    (d d2 : ℕ) (selfM past : Bool) (b : Bool) :
    Run prog 1
      ⟨some (.p1PopB false selfM past true), true,
        st xRem wRem [] r1 row2 (b :: ww1) w2 (List.replicate d true)
          (List.replicate d2 true) rstar [] []⟩
      ⟨some (.p1ReadSave ((d == 0) && !past) (past || (d == 0))), false,
        st xRem wRem [] r1 row2 ww1 w2 (List.replicate (d - 1) true)
          (List.replicate (if d = 0 then d2 else d2 + 1) true) rstar [] []⟩ := by
  apply Run.single
  cases d with
  | zero =>
    simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
      update_of_ne, List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.cond_false,
      Nat.zero_sub, beq_self_eq_true, Bool.true_and, Bool.or_true, List.tail_cons,
      TM2.Cfg.mk.injEq, true_and]
    funext k; cases k <;> rfl
  | succ d0 =>
    have h0 : (d0 + 1 == 0) = false := rfl
    simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
      update_of_ne, List.replicate_succ, Nat.add_sub_cancel, Nat.succ_ne_zero, h0,
      Bool.false_and, Bool.or_false, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
    funext k; cases k <;> rfl

private theorem pass1_run (xRem wRem row2 w2 : List Bool) (d d2 : ℕ) (past : Bool)
    (acc : Option (Bool × ℕ)) (selfM : Bool) (rstar : List Bool)
    (hacc : match acc with
      | none => rstar = []
      | some (sm, r0) => selfM = sm ∧ rstar = encodeNat r0)
    (r1 ww1 : List Bool) (v : Bool) :
    match pass1Check d past acc r1 ww1 with
    | some (sm, r0) =>
      ∃ v' d' d2', d' + d2' = d + d2 ∧
        RunLe prog (6 * r1.length + 2)
          ⟨some (.p1 acc.isSome selfM past), v,
            st xRem wRem [] r1 row2 ww1 w2 (List.replicate d true)
              (List.replicate d2 true) rstar [] []⟩
          ⟨some (.p1Rest sm), v',
            st xRem wRem [] [] row2 [] w2 (List.replicate d' true)
              (List.replicate d2' true) (encodeNat r0) [] []⟩
    | none =>
      ∃ v' S, RunLe prog (6 * r1.length + 2)
        ⟨some (.p1 acc.isSome selfM past), v,
          st xRem wRem [] r1 row2 ww1 w2 (List.replicate d true)
            (List.replicate d2 true) rstar [] []⟩
        ⟨some .no, v', S⟩ := by
  cases r1 with
  | nil =>
    cases ww1 with
    | nil =>
      cases acc with
      | none =>
        have hpc : pass1Check d past none [] [] = none := rfl
        simp only [hpc, Option.isSome_none]
        exact ⟨true, st xRem wRem [] [] row2 [] w2 (List.replicate d true)
          (List.replicate d2 true) rstar [] [],
          (Run.single (by simp [prog, TM2.stepAux, st])).le (by omega)⟩
      | some sr =>
        rcases sr with ⟨sm, r0⟩
        obtain ⟨hsm, rfl⟩ := hacc
        subst hsm
        have hpc : pass1Check d past (some (selfM, r0)) [] [] = some (selfM, r0) := rfl
        simp only [hpc, Option.isSome_some]
        refine ⟨true, d, d2, rfl, (Run.single ?_).le (by simp)⟩
        simp [prog, TM2.stepAux, st]
    | cons m ww1' =>
      have hpc : pass1Check d past acc [] (m :: ww1') = none := by
        unfold pass1Check
        have h0 : bitDecode (α := List ℕ) [] = some [] := rfl
        rw [h0]
        cases ww1' with
        | nil => rfl
        | cons b rest =>
          simp only [decodeRow]
          cases decodeRow rest <;> rfl
      simp only [hpc]
      exact ⟨false, st xRem wRem [] [] row2 (m :: ww1') w2 (List.replicate d true)
        (List.replicate d2 true) rstar [] [],
        (Run.single (by simp [prog, TM2.stepAux, st])).le (by omega)⟩
  | cons b1 r1s =>
    cases ww1 with
    | nil =>
      have hpc : pass1Check d past acc (b1 :: r1s) [] = none := by
        unfold pass1Check
        have h0 : decodeRow [] = some [] := rfl
        rw [h0]
        cases hd : bitDecode (α := List ℕ) (b1 :: r1s) with
        | none => rfl
        | some rs =>
          cases rs with
          | nil => exact absurd ((bitDecode_list_nat_nil_iff _).mp hd) (by simp)
          | cons _ _ => rfl
      simp only [hpc]
      exact ⟨false, st xRem wRem [] (b1 :: r1s) row2 [] w2 (List.replicate d true)
        (List.replicate d2 true) rstar [] [],
        (Run.single (by simp [prog, TM2.stepAux, st])).le (by omega)⟩
    | cons m ww1' =>
      have hstep1 : Run prog 1
          ⟨some (.p1 acc.isSome selfM past), v,
            st xRem wRem [] (b1 :: r1s) row2 (m :: ww1') w2 (List.replicate d true)
              (List.replicate d2 true) rstar [] []⟩
          ⟨some (.p1PopB acc.isSome selfM past m), m,
            st xRem wRem [] (b1 :: r1s) row2 ww1' w2 (List.replicate d true)
              (List.replicate d2 true) rstar [] []⟩ := by
        apply Run.single
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, Option.getD_some, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
        funext k; cases k <;> rfl
      cases ww1' with
      | nil =>
        have hpc : pass1Check d past acc (b1 :: r1s) [m] = none := by
          simp [pass1Check, decodeRow]
        simp only [hpc]
        have hstep2 : Run prog 1
            ⟨some (.p1PopB acc.isSome selfM past m), m,
              st xRem wRem [] (b1 :: r1s) row2 [] w2 (List.replicate d true)
                (List.replicate d2 true) rstar [] []⟩
            ⟨some .no, false,
              st xRem wRem [] (b1 :: r1s) row2 [] w2 (List.replicate d true)
                (List.replicate d2 true) rstar [] []⟩ :=
          Run.single (by simp [prog, TM2.stepAux, st])
        exact ⟨false, _, (hstep1.trans hstep2).le (by simp)⟩
      | cons b ww1'' =>
        by_cases hdup : m = true ∧ acc.isSome = true
        · obtain ⟨rfl, hsome⟩ := hdup
          obtain ⟨sr, rfl⟩ := Option.isSome_iff_exists.mp hsome
          have hpc : pass1Check d past (some sr) (b1 :: r1s) (true :: b :: ww1'') = none := by
            unfold pass1Check
            cases hd : bitDecode (α := List ℕ) (b1 :: r1s) with
            | none => rfl
            | some rs =>
              cases rs with
              | nil => exact absurd ((bitDecode_list_nat_nil_iff _).mp hd) (by simp)
              | cons r rs =>
                simp only [decodeRow]
                cases decodeRow ww1'' <;> simp [pass1Aux]
          simp only [hpc]
          have hstep2 : Run prog 1
              ⟨some (.p1PopB true selfM past true), true,
                st xRem wRem [] (b1 :: r1s) row2 (b :: ww1'') w2 (List.replicate d true)
                  (List.replicate d2 true) rstar [] []⟩
              ⟨some .no, false,
                st xRem wRem [] (b1 :: r1s) row2 ww1'' w2 (List.replicate d true)
                  (List.replicate d2 true) rstar [] []⟩ := by
            apply Run.single
            simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
              Bool.cond_true, Bool.and_self, ↓reduceIte, List.tail_cons, TM2.Cfg.mk.injEq,
              true_and]
            funext k; cases k <;> rfl
          exact ⟨false, _, (hstep1.trans hstep2).le (by simp)⟩
        · let isDiag := (d == 0) && !past
          let d' := d - 1
          let d2' := if d = 0 then d2 else d2 + 1
          let past' := past || (d == 0)
          have hdd : d' + d2' = d + d2 := by dsimp [d', d2']; split <;> omega
          cases hu : undelimit (b1 :: r1s) with
          | none =>
            have hpc : pass1Check d past acc (b1 :: r1s) (m :: b :: ww1'') = none := by
              unfold pass1Check
              rw [decode_list_none_of_undelimit_none (by simp) hu]
            simp only [hpc]
            cases m with
            | false =>
              have hstep2 := p1PopB_step_false xRem wRem (b1 :: r1s) row2 ww1'' w2 rstar
                d d2 acc.isSome selfM past b
              obtain ⟨v', S, hstep3⟩ := TMHelpers.skipBlock_run_none (M := prog) (a := .row1)
                (d := some) (self := .p1Skip acc.isSome selfM past')
                (good := .p1 acc.isSome selfM past') (bad := .no) rfl id (fun _ => rfl)
                (b1 :: r1s) false
                (st xRem wRem [] (b1 :: r1s) row2 ww1'' w2 (List.replicate d' true)
                  (List.replicate d2' true) rstar [] []) (by simp [st]) hu
              exact ⟨v', S, (((hstep1.trans hstep2).le le_rfl).trans hstep3).mono
                (by simp; omega)⟩
            | true =>
              have hacc0 : acc = none := by
                cases acc with
                | none => rfl
                | some _ => exact absurd ⟨rfl, rfl⟩ hdup
              subst hacc0
              have hstep2 := p1PopB_step_true xRem wRem (b1 :: r1s) row2 ww1'' w2 rstar
                d d2 selfM past b
              obtain ⟨v', S, hstep3⟩ := Block.run_none (M := prog) (a := .row1) (b := .buf)
                (d := some) (g := id) (self := .p1ReadSave isDiag past')
                (good := .p1Norm isDiag past') (bad := .no) rfl (by decide) id (fun _ => rfl)
                (b1 :: r1s) false
                (st xRem wRem [] (b1 :: r1s) row2 ww1'' w2 (List.replicate d' true)
                  (List.replicate d2' true) rstar [] []) (by simp [st]) hu
              exact ⟨v', S, (((hstep1.trans hstep2).le le_rfl).trans hstep3).mono
                (by simp; omega)⟩
          | some pr =>
            obtain ⟨p, rest⟩ := pr
            have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
            have hlen_lt : rest.length < (b1 :: r1s).length := by
              have := congrArg List.length he
              simp only [List.length_cons, List.length_append, length_delimit] at this ⊢
              omega
            have hblen : (b1 :: r1s).length = 2 * p.length + 1 + rest.length := by
              rw [he, List.length_append, length_delimit]
            have hdec : bitDecode (α := List ℕ) (b1 :: r1s) =
                (bitDecode (α := List ℕ) rest).map (decodeNat p :: ·) := by
              rw [he, decode_list_delimit]
              rfl
            cases m with
            | false =>
              have hpc_eq : pass1Check d past acc (b1 :: r1s) (false :: b :: ww1'') =
                  pass1Check d' past' acc rest ww1'' := by
                unfold pass1Check
                rw [hdec]
                simp only [decodeRow]
                cases bitDecode (α := List ℕ) rest <;> cases decodeRow ww1'' <;>
                  simp [pass1Aux, d', past']
              have hstep2 := p1PopB_step_false xRem wRem (delimit p ++ rest) row2 ww1'' w2 rstar
                d d2 acc.isSome selfM past b
              have hstep3 := TMHelpers.skipBlock_run_delimit (M := prog) (a := .row1)
                (d := some) (self := .p1Skip acc.isSome selfM past')
                (good := .p1 acc.isSome selfM past') (bad := .no) rfl id (fun _ => rfl)
                p rest false
                (st xRem wRem [] (delimit p ++ rest) row2 ww1'' w2
                  (List.replicate d' true) (List.replicate d2' true) rstar [] [])
                (by simp [st])
              have hS3 : update (st xRem wRem [] (delimit p ++ rest) row2 ww1'' w2
                  (List.replicate d' true) (List.replicate d2' true) rstar [] []) .row1 rest =
                  st xRem wRem [] rest row2 ww1'' w2
                    (List.replicate d' true) (List.replicate d2' true) rstar [] [] := by
                funext k; cases k <;> rfl
              rw [hS3] at hstep3
              rw [he] at hstep1
              have ih := pass1_run xRem wRem row2 w2 d' d2' past' acc selfM rstar hacc
                rest ww1'' false
              rw [hpc_eq]
              cases hres : pass1Check d' past' acc rest ww1'' with
              | none =>
                simp only [hres] at ih ⊢
                obtain ⟨v', S, h4⟩ := ih
                have htot := (((hstep1.trans hstep2).trans hstep3).le le_rfl).trans h4
                rw [← he] at htot
                exact ⟨v', S, htot.mono (by omega)⟩
              | some sr =>
                rcases sr with ⟨sm, r0⟩
                simp only [hres] at ih ⊢
                obtain ⟨v', d₁, d₂, hdd', h4⟩ := ih
                have htot := (((hstep1.trans hstep2).trans hstep3).le le_rfl).trans h4
                rw [← he] at htot
                exact ⟨v', d₁, d₂, hdd'.trans hdd, htot.mono (by omega)⟩
            | true =>
              have hacc0 : acc = none := by
                cases acc with
                | none => rfl
                | some _ => exact absurd ⟨rfl, rfl⟩ hdup
              subst hacc0
              have hrstar0 : rstar = [] := hacc
              subst hrstar0
              have hpc_eq : pass1Check d past none (b1 :: r1s) (true :: b :: ww1'') =
                  pass1Check d' past' (some (isDiag, decodeNat p)) rest ww1'' := by
                unfold pass1Check
                rw [hdec]
                simp only [decodeRow]
                cases bitDecode (α := List ℕ) rest <;> cases decodeRow ww1'' <;>
                  simp [pass1Aux, isDiag, d', past']
              have hstep2 := p1PopB_step_true xRem wRem (delimit p ++ rest) row2 ww1'' w2 []
                d d2 selfM past b
              obtain ⟨S₃, hstep3, h3r, h3b, h3k⟩ := Block.run_delimit (M := prog) (a := .row1)
                (b := .buf) (d := some) (g := id) (self := .p1ReadSave isDiag past')
                (good := .p1Norm isDiag past') (bad := .no) rfl (by decide) id (fun _ => rfl)
                p rest false
                (st xRem wRem [] (delimit p ++ rest) row2 ww1'' w2
                  (List.replicate d' true) (List.replicate d2' true) [] [] [])
                (by simp [st])
              have hS₃ : S₃ = st xRem wRem p.reverse rest row2 ww1'' w2
                  (List.replicate d' true) (List.replicate d2' true) [] [] [] := by
                funext k; cases k
                · exact h3k .xRem (by decide) (by decide)
                · exact h3k .wRem (by decide) (by decide)
                · simpa [st] using h3b
                · exact h3r
                · exact h3k .row2 (by decide) (by decide)
                · exact h3k .w1 (by decide) (by decide)
                · exact h3k .w2 (by decide) (by decide)
                · exact h3k .diag (by decide) (by decide)
                · exact h3k .diag2 (by decide) (by decide)
                · exact h3k .rstar (by decide) (by decide)
                · exact h3k .cur (by decide) (by decide)
                · exact h3k .rcmp (by decide) (by decide)
              rw [hS₃] at hstep3
              have hstep4 : Run prog 1
                  ⟨some (.p1Norm isDiag past'), false,
                    st xRem wRem p.reverse rest row2 ww1'' w2
                      (List.replicate d' true) (List.replicate d2' true) [] [] []⟩
                  ⟨some (.p1RevRstar isDiag past'), decide (p.getLast? = some false),
                    st xRem wRem (normalizeNat p).reverse rest row2 ww1'' w2
                      (List.replicate d' true) (List.replicate d2' true) [] [] []⟩ := by
                apply Run.single
                rw [List.getLast?_eq_head?_reverse]
                cases hp : p.reverse.head? with
                | none =>
                  simp only [prog, TM2.stepAux, st, hp, reduceCtorEq, decide_false, id_eq,
                    Bool.cond_false, normalizeNat, List.getLast?_eq_head?_reverse, ↓reduceIte]
                | some c =>
                  cases c with
                  | false =>
                    simp only [prog, TM2.stepAux, st, hp, decide_true, id_eq, Bool.cond_true,
                      normalizeNat, List.getLast?_eq_head?_reverse, ↓reduceIte,
                      List.reverse_append, List.reverse_singleton, List.singleton_append,
                      TM2.Cfg.mk.injEq, true_and]
                    funext k; cases k <;> rfl
                  | true =>
                    simp only [prog, TM2.stepAux, st, hp, Option.some.injEq, Bool.true_eq_false,
                      decide_false, id_eq, Bool.cond_false, normalizeNat,
                      List.getLast?_eq_head?_reverse, ↓reduceIte]
              obtain ⟨v₅, S₅, hstep5, h5b, h5r, h5k⟩ := moveB_run (M := prog) (a := .buf)
                (b := .rstar) (d := some) (g := id) (self := .p1RevRstar isDiag past')
                (next := .p1 true isDiag past') rfl (by decide)
                (normalizeNat p).reverse (normalizeNat p).reverse [] _
                (st xRem wRem (normalizeNat p).reverse rest row2 ww1'' w2
                  (List.replicate d' true) (List.replicate d2' true) [] [] [])
                (by simp [st]) rfl rfl
              have hS₅ : S₅ = st xRem wRem [] rest row2 ww1'' w2
                  (List.replicate d' true) (List.replicate d2' true)
                  (encodeNat (decodeNat p)) [] [] := by
                funext k; cases k
                · exact h5k .xRem (by decide) (by decide)
                · exact h5k .wRem (by decide) (by decide)
                · exact h5b
                · exact h5k .row1 (by decide) (by decide)
                · exact h5k .row2 (by decide) (by decide)
                · exact h5k .w1 (by decide) (by decide)
                · exact h5k .w2 (by decide) (by decide)
                · exact h5k .diag (by decide) (by decide)
                · exact h5k .diag2 (by decide) (by decide)
                · simpa [st, normalizeNat_eq_encode_decode] using h5r
                · exact h5k .cur (by decide) (by decide)
                · exact h5k .rcmp (by decide) (by decide)
              rw [hS₅] at hstep5
              rw [he] at hstep1
              have ih := pass1_run xRem wRem row2 w2 d' d2' past'
                (some (isDiag, decodeNat p)) isDiag (encodeNat (decodeNat p)) ⟨rfl, rfl⟩
                rest ww1'' v₅
              have hnorm := length_normalizeNat_le p
              rw [hpc_eq]
              cases hres : pass1Check d' past' (some (isDiag, decodeNat p)) rest ww1'' with
              | none =>
                simp only [hres] at ih ⊢
                obtain ⟨v', S, h6⟩ := ih
                have htot := (((((hstep1.trans hstep2).trans hstep3).trans hstep4).trans
                  hstep5).le le_rfl).trans h6
                rw [← he] at htot
                exact ⟨v', S, htot.mono (by simp only [List.length_reverse]; omega)⟩
              | some sr =>
                rcases sr with ⟨sm, r0⟩
                simp only [hres] at ih ⊢
                obtain ⟨v', d₁, d₂, hdd', h6⟩ := ih
                have htot := (((((hstep1.trans hstep2).trans hstep3).trans hstep4).trans
                  hstep5).le le_rfl).trans h6
                rw [← he] at htot
                exact ⟨v', d₁, d₂, hdd'.trans hdd,
                  htot.mono (by simp only [List.length_reverse]; omega)⟩
termination_by r1.length
decreasing_by
  all_goals exact hlen_lt

private theorem drainRstar_run (xRem wRem diag diag2 rstar : List Bool) (v : Bool) :
    ∃ v', Run prog (rstar.length + 1)
      ⟨some .drainRstar, v, st xRem wRem [] [] [] [] [] diag diag2 rstar [] []⟩
      ⟨some .p2NextDiag, v', st xRem wRem [] [] [] [] [] diag diag2 [] [] []⟩ := by
  induction rstar generalizing v with
  | nil =>
    exact ⟨false, Run.single (by simp [prog, TM2.stepAux, st])⟩
  | cons b rs ih =>
    have h1 : Run prog 1
        ⟨some .drainRstar, v, st xRem wRem [] [] [] [] [] diag diag2 (b :: rs) [] []⟩
        ⟨some .drainRstar, false, st xRem wRem [] [] [] [] [] diag diag2 rs [] []⟩ := by
      apply Run.single
      simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
        Bool.cond_true, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl
    obtain ⟨v', h2⟩ := ih false
    exact ⟨v', (h1.trans h2).of_eq (by simp; omega)⟩

private theorem decodeRow_eq_some_iff (w : List Bool) (cs : List (Bool × Bool)) :
    decodeRow w = some cs ↔ w = encodeRow cs := by
  constructor
  · intro h
    cases w with
    | nil =>
      simp only [decodeRow, Option.some.injEq] at h
      subst h; rfl
    | cons m w =>
      cases w with
      | nil => simp [decodeRow] at h
      | cons b rest =>
        simp only [decodeRow, Option.map_eq_some_iff] at h
        obtain ⟨cs', hcs', rfl⟩ := h
        have ih := (decodeRow_eq_some_iff rest cs').mp hcs'
        change m :: b :: rest = m :: b :: encodeRow cs'
        rw [ih]
  · rintro rfl
    exact decodeRow_encodeRow cs
termination_by w.length

private theorem decodeNat_size_le_of_mem {ps : List (List Bool)} {p : List Bool} (hp : p ∈ ps) :
    (decodeNat p).size ≤ (ps.map delimit).flatten.length := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    have hq : (decodeNat q).size ≤ q.length + 1 := by
      rw [← MetaMathlibExt.BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
      exact length_normalizeNat_le q
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    · have := ih hp; omega

private theorem pass2_run (xRem wRem : List Bool) (d d2 : ℕ) (past selfM : Bool) (r0 : ℕ)
    (ps : List (List Bool)) (cs : List (Bool × Bool)) (hlen : ps.length = cs.length) (v : Bool) :
    ∃ v' S, RunLe prog ((ps.map delimit).flatten.length * (3 * r0.size + 10) + 1)
      ⟨some (.p2 selfM past), v,
        st xRem wRem [] [] (ps.map delimit).flatten [] (encodeRow cs)
          (List.replicate d true) (List.replicate d2 true) (encodeNat r0) [] []⟩
      ⟨some (if pass2Aux d past selfM r0 (ps.map decodeNat) cs then .drainRstar else .no),
        v', S⟩ ∧
      (pass2Aux d past selfM r0 (ps.map decodeNat) cs = true →
        ∃ d' d2', d' + d2' = d + d2 ∧
          S = st xRem wRem [] [] [] [] [] (List.replicate d' true)
            (List.replicate d2' true) (encodeNat r0) [] []) := by
  induction ps generalizing d d2 past cs v with
  | nil =>
    cases cs with
    | nil =>
      refine ⟨true, _, (Run.single ?_).le (by simp), fun _ => ⟨d, d2, rfl, rfl⟩⟩
      simp [prog, TM2.stepAux, st, encodeRow, pass2Aux]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      rcases c with ⟨m, b⟩
      have hlen' : ps.length = cs.length := by simpa using hlen
      let isDiag := (d == 0) && !past
      let d' := d - 1
      let d2' := if d = 0 then d2 else d2 + 1
      let past' := past || (d == 0)
      have hdd : d' + d2' = d + d2 := by dsimp [d', d2']; split <;> omega
      have hdel_ne : (delimit p ++ (ps.map delimit).flatten).head?.isSome = true := by
        cases p <;> simp [delimit]
      have hstep1 : Run prog 1
          ⟨some (.p2 selfM past), v,
            st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
              (m :: b :: encodeRow cs) (List.replicate d true) (List.replicate d2 true)
              (encodeNat r0) [] []⟩
          ⟨some (.p2PopB selfM past), false,
            st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
              (b :: encodeRow cs) (List.replicate d true) (List.replicate d2 true)
              (encodeNat r0) [] []⟩ := by
        apply Run.single
        simp only [prog, TM2.stepAux, st, hdel_ne, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
        funext k; cases k <;> rfl
      have hskip_branch : (isDiag = true ∨ b = true) →
          Run prog 1
            ⟨some (.p2PopB selfM past), false,
              st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
                (b :: encodeRow cs) (List.replicate d true) (List.replicate d2 true)
                (encodeNat r0) [] []⟩
            ⟨some (.p2Skip selfM past'), false,
              st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
                (encodeRow cs) (List.replicate d' true) (List.replicate d2' true)
                (encodeNat r0) [] []⟩ := by
        intro hsb
        apply Run.single
        cases b with
        | true =>
          cases d with
          | zero =>
            simp only [prog, TM2.stepAux, st, d', d2', past', List.head?_cons, Option.isSome_some,
              id_eq, Option.getD_some, Bool.cond_true, ne_eq, reduceCtorEq, not_false_eq_true,
              update_of_ne, List.replicate_zero, List.head?_nil, Option.isSome_none,
              Bool.cond_false, Nat.zero_sub, beq_self_eq_true, Bool.or_true, List.tail_cons,
              TM2.Cfg.mk.injEq, true_and]
            funext k; cases k <;> rfl
          | succ d0 =>
            have h0 : (d0 + 1 == 0) = false := rfl
            simp only [prog, TM2.stepAux, st, d', d2', past', List.head?_cons, Option.isSome_some,
              id_eq, Option.getD_some, Bool.cond_true, ne_eq, reduceCtorEq, not_false_eq_true,
              update_of_ne, List.replicate_succ, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte,
              h0, Bool.or_false, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
            funext k; cases k <;> rfl
        | false =>
          have hd0 : d = 0 ∧ past = false := by
            rcases hsb with hd | hb
            · simp only [isDiag, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hd
              exact hd
            · cases hb
          obtain ⟨rfl, rfl⟩ := hd0
          simp only [prog, TM2.stepAux, st, d', d2', past', List.head?_cons, Option.isSome_some,
            id_eq, Option.getD_some, Bool.cond_true, Bool.cond_false, ne_eq, reduceCtorEq,
            not_false_eq_true, update_of_ne, List.replicate_zero, List.head?_nil,
            Option.isSome_none, Bool.not_false, ↓reduceIte, Nat.zero_sub, beq_self_eq_true,
            Bool.false_or, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
          funext k; cases k <;> rfl
      by_cases hsb : isDiag = true ∨ b = true
      · have hstep2 := hskip_branch hsb
        have hstep3 := TMHelpers.skipBlock_run_delimit (M := prog) (a := .row2) (d := some)
          (self := .p2Skip selfM past') (good := .p2 selfM past') (bad := .no) rfl id
          (fun _ => rfl) p (ps.map delimit).flatten false
          (st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) [] (encodeRow cs)
            (List.replicate d' true) (List.replicate d2' true) (encodeNat r0) [] [])
          (by simp [st])
        have hS3 : update (st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
            (encodeRow cs) (List.replicate d' true) (List.replicate d2' true) (encodeNat r0) [] [])
            .row2 (ps.map delimit).flatten =
            st xRem wRem [] [] (ps.map delimit).flatten [] (encodeRow cs)
              (List.replicate d' true) (List.replicate d2' true) (encodeNat r0) [] [] := by
          funext k; cases k <;> rfl
        rw [hS3] at hstep3
        obtain ⟨v', S, h4, h4ok⟩ := ih d' d2' past' cs hlen' false
        have hok : (isDiag || b || (!selfM && !decide (decodeNat p < r0))) = true := by
          rcases hsb with h | h <;> simp [h]
        have hp2 : pass2Aux d past selfM r0 ((p :: ps).map decodeNat) ((m, b) :: cs) =
            pass2Aux d' past' selfM r0 (ps.map decodeNat) cs := by
          simp only [List.map_cons, pass2Aux]
          change ((isDiag || b || (!selfM && !decide (decodeNat p < r0))) && _) = _
          rw [hok, Bool.true_and]
        refine ⟨v', S, ?_, fun h => ?_⟩
        · rw [hp2]
          change RunLe prog _
            ⟨some (.p2 selfM past), v,
              st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
                (m :: b :: encodeRow cs) (List.replicate d true) (List.replicate d2 true)
                (encodeNat r0) [] []⟩ _
          exact (((hstep1.trans hstep2).trans hstep3).le le_rfl |>.trans h4).mono (by
            simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
              Nat.add_mul]
            nlinarith)
        · rw [hp2] at h
          obtain ⟨d₁, d₂, hdd', rfl⟩ := h4ok h
          exact ⟨d₁, d₂, hdd'.trans hdd, rfl⟩
      · push Not at hsb
        have hdiagF : isDiag = false := Bool.eq_false_iff.mpr hsb.1
        have hbF : b = false := Bool.eq_false_iff.mpr hsb.2
        subst hbF
        cases selfM with
        | true =>
          have hstep2 : Run prog 1
              ⟨some (.p2PopB true past), false,
                st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
                  (false :: encodeRow cs) (List.replicate d true) (List.replicate d2 true)
                  (encodeNat r0) [] []⟩
              ⟨some .no, false,
                st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
                  (encodeRow cs) (List.replicate d' true) (List.replicate d2' true)
                  (encodeNat r0) [] []⟩ := by
            apply Run.single
            cases d with
            | zero =>
              have hpT : past = true := by
                cases past with
                | true => rfl
                | false => simp [isDiag] at hdiagF
              subst hpT
              simp only [prog, TM2.stepAux, st, d', d2', List.head?_cons, Option.isSome_some,
                id_eq, Option.getD_some, Bool.cond_true, Bool.cond_false, ne_eq, reduceCtorEq,
                not_false_eq_true, update_of_ne, List.replicate_zero, List.head?_nil,
                Option.isSome_none, Bool.not_true, ↓reduceIte, Nat.zero_sub, List.tail_cons,
                TM2.Cfg.mk.injEq, true_and]
              funext k; cases k <;> rfl
            | succ d0 =>
              simp only [prog, TM2.stepAux, st, d', d2', List.head?_cons, Option.isSome_some,
                id_eq, Option.getD_some, Bool.cond_true, Bool.cond_false, ne_eq, reduceCtorEq,
                not_false_eq_true, update_of_ne, List.replicate_succ, Nat.add_sub_cancel,
                ↓reduceIte, Nat.succ_ne_zero, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
              funext k; cases k <;> rfl
          have hp2 : pass2Aux d past true r0 ((p :: ps).map decodeNat) ((m, false) :: cs) =
              false := by
            simp only [List.map_cons, pass2Aux]
            change ((isDiag || false || (!true && !decide (decodeNat p < r0))) && _) = false
            simp [hdiagF]
          refine ⟨false, st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
            (encodeRow cs) (List.replicate d' true) (List.replicate d2' true)
            (encodeNat r0) [] [], ?_, fun h => by rw [hp2] at h; cases h⟩
          rw [hp2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          change RunLe prog _
            ⟨some (.p2 true past), v,
              st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
                (m :: false :: encodeRow cs) (List.replicate d true) (List.replicate d2 true)
                (encodeNat r0) [] []⟩ _
          exact (hstep1.trans hstep2).le (by
            simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
              Nat.add_mul]
            nlinarith)
        | false =>
          have hstep2 : Run prog 1
              ⟨some (.p2PopB false past), false,
                st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
                  (false :: encodeRow cs) (List.replicate d true) (List.replicate d2 true)
                  (encodeNat r0) [] []⟩
              ⟨some (.p2ReadCur past'), false,
                st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
                  (encodeRow cs) (List.replicate d' true) (List.replicate d2' true)
                  (encodeNat r0) [] []⟩ := by
            apply Run.single
            cases d with
            | zero =>
              have hpT : past = true := by
                cases past with
                | true => rfl
                | false => simp [isDiag] at hdiagF
              subst hpT
              simp only [prog, TM2.stepAux, st, d', d2', past', List.head?_cons,
                Option.isSome_some, id_eq, Option.getD_some, Bool.cond_true, Bool.cond_false,
                ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, List.replicate_zero,
                List.head?_nil, Option.isSome_none, Bool.not_true, ↓reduceIte, Nat.zero_sub,
                beq_self_eq_true, Bool.or_true, List.tail_cons, TM2.Cfg.mk.injEq, true_and]
              funext k; cases k <;> rfl
            | succ d0 =>
              have h0 : (d0 + 1 == 0) = false := rfl
              simp only [prog, TM2.stepAux, st, d', d2', past', List.head?_cons,
                Option.isSome_some, id_eq, Option.getD_some, Bool.cond_true, Bool.cond_false,
                ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, List.replicate_succ,
                Nat.add_sub_cancel, ↓reduceIte, Nat.succ_ne_zero, h0, Bool.or_false,
                List.tail_cons, TM2.Cfg.mk.injEq, true_and]
              funext k; cases k <;> rfl
          obtain ⟨S₃, hstep3, h3r, h3b, h3k⟩ := Block.run_delimit (M := prog) (a := .row2)
            (b := .buf) (d := some) (g := id) (self := .p2ReadCur past')
            (good := .p2NormCur past') (bad := .no) rfl (by decide) id (fun _ => rfl)
            p (ps.map delimit).flatten false
            (st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) [] (encodeRow cs)
              (List.replicate d' true) (List.replicate d2' true) (encodeNat r0) [] [])
            (by simp [st])
          have hS₃ : S₃ = st xRem wRem p.reverse [] (ps.map delimit).flatten [] (encodeRow cs)
              (List.replicate d' true) (List.replicate d2' true) (encodeNat r0) [] [] := by
            funext k; cases k
            · exact h3k .xRem (by decide) (by decide)
            · exact h3k .wRem (by decide) (by decide)
            · simpa [st] using h3b
            · exact h3k .row1 (by decide) (by decide)
            · exact h3r
            · exact h3k .w1 (by decide) (by decide)
            · exact h3k .w2 (by decide) (by decide)
            · exact h3k .diag (by decide) (by decide)
            · exact h3k .diag2 (by decide) (by decide)
            · exact h3k .rstar (by decide) (by decide)
            · exact h3k .cur (by decide) (by decide)
            · exact h3k .rcmp (by decide) (by decide)
          rw [hS₃] at hstep3
          have hstep4 : Run prog 1
              ⟨some (.p2NormCur past'), false,
                st xRem wRem p.reverse [] (ps.map delimit).flatten [] (encodeRow cs)
                  (List.replicate d' true) (List.replicate d2' true) (encodeNat r0) [] []⟩
              ⟨some (.p2RevCur past'), decide (p.getLast? = some false),
                st xRem wRem (normalizeNat p).reverse [] (ps.map delimit).flatten [] (encodeRow cs)
                  (List.replicate d' true) (List.replicate d2' true) (encodeNat r0) [] []⟩ := by
            apply Run.single
            rw [List.getLast?_eq_head?_reverse]
            cases hp : p.reverse.head? with
            | none =>
              simp only [prog, TM2.stepAux, st, hp, reduceCtorEq, decide_false, id_eq,
                Bool.cond_false, normalizeNat, List.getLast?_eq_head?_reverse, ↓reduceIte]
            | some c =>
              cases c with
              | false =>
                simp only [prog, TM2.stepAux, st, hp, decide_true, id_eq, Bool.cond_true,
                  normalizeNat, List.getLast?_eq_head?_reverse, ↓reduceIte,
                  List.reverse_append, List.reverse_singleton, List.singleton_append,
                  TM2.Cfg.mk.injEq, true_and]
                funext k; cases k <;> rfl
              | true =>
                simp only [prog, TM2.stepAux, st, hp, Option.some.injEq, Bool.true_eq_false,
                  decide_false, id_eq, Bool.cond_false, normalizeNat,
                  List.getLast?_eq_head?_reverse, ↓reduceIte]
          obtain ⟨v₅, S₅, hstep5, h5b, h5c, h5k⟩ := moveB_run (M := prog) (a := .buf) (b := .cur)
            (d := some) (g := id) (self := .p2RevCur past') (next := .p2CopyR1 past')
            rfl (by decide) (normalizeNat p).reverse (normalizeNat p).reverse [] _
            (st xRem wRem (normalizeNat p).reverse [] (ps.map delimit).flatten [] (encodeRow cs)
              (List.replicate d' true) (List.replicate d2' true) (encodeNat r0) [] [])
            (by simp [st]) rfl rfl
          have hS₅ : S₅ = st xRem wRem [] [] (ps.map delimit).flatten [] (encodeRow cs)
              (List.replicate d' true) (List.replicate d2' true) (encodeNat r0)
              (encodeNat (decodeNat p)) [] := by
            funext k; cases k
            · exact h5k .xRem (by decide) (by decide)
            · exact h5k .wRem (by decide) (by decide)
            · exact h5b
            · exact h5k .row1 (by decide) (by decide)
            · exact h5k .row2 (by decide) (by decide)
            · exact h5k .w1 (by decide) (by decide)
            · exact h5k .w2 (by decide) (by decide)
            · exact h5k .diag (by decide) (by decide)
            · exact h5k .diag2 (by decide) (by decide)
            · exact h5k .rstar (by decide) (by decide)
            · simpa [st, normalizeNat_eq_encode_decode] using h5c
            · exact h5k .rcmp (by decide) (by decide)
          rw [hS₅] at hstep5
          obtain ⟨S₆, hstep6, h6r, h6b, h6rc, h6k⟩ := copyB_run (M := prog) (a := .rstar)
            (b := .rcmp) (t := .buf) (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
            (first := .p2CopyR1 past') (second := .p2CopyR2 past') (next := .p2Cmp past' .eq)
            rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
            (encodeNat r0) [] v₅
            (st xRem wRem [] [] (ps.map delimit).flatten [] (encodeRow cs)
              (List.replicate d' true) (List.replicate d2' true) (encodeNat r0)
              (encodeNat (decodeNat p)) [])
            (by simp [st]) rfl rfl
          have hS₆ : S₆ = st xRem wRem [] [] (ps.map delimit).flatten [] (encodeRow cs)
              (List.replicate d' true) (List.replicate d2' true) (encodeNat r0)
              (encodeNat (decodeNat p)) (encodeNat r0) := by
            funext k; cases k
            · exact h6k .xRem (by decide) (by decide) (by decide)
            · exact h6k .wRem (by decide) (by decide) (by decide)
            · exact h6b
            · exact h6k .row1 (by decide) (by decide) (by decide)
            · exact h6k .row2 (by decide) (by decide) (by decide)
            · exact h6k .w1 (by decide) (by decide) (by decide)
            · exact h6k .w2 (by decide) (by decide) (by decide)
            · exact h6k .diag (by decide) (by decide) (by decide)
            · exact h6k .diag2 (by decide) (by decide) (by decide)
            · exact h6r
            · exact h6k .cur (by decide) (by decide) (by decide)
            · simpa [st] using h6rc
          rw [hS₆] at hstep6
          obtain ⟨v₇, hstep7⟩ := bo_run past' (decodeNat p) r0 false
            (st xRem wRem [] [] (ps.map delimit).flatten [] (encodeRow cs)
              (List.replicate d' true) (List.replicate d2' true) (encodeNat r0)
              (encodeNat (decodeNat p)) (encodeNat r0)) rfl rfl
          have hS₇ : update (update (st xRem wRem [] [] (ps.map delimit).flatten [] (encodeRow cs)
              (List.replicate d' true) (List.replicate d2' true) (encodeNat r0)
              (encodeNat (decodeNat p)) (encodeNat r0)) .cur []) .rcmp [] =
              st xRem wRem [] [] (ps.map delimit).flatten [] (encodeRow cs)
                (List.replicate d' true) (List.replicate d2' true) (encodeNat r0) [] [] := by
            funext k; cases k <;> rfl
          rw [hS₇] at hstep7
          have hnorm := length_normalizeNat_le p
          have hpsize : (decodeNat p).size ≤ p.length + 1 := by
            rw [← MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
              ← normalizeNat_eq_encode_decode]
            exact hnorm
          have hpre := (((((hstep1.trans hstep2).trans hstep3).trans hstep4).trans hstep5).trans
            hstep6).le le_rfl |>.trans hstep7
          by_cases hlt : decodeNat p < r0
          · have hp2 : pass2Aux d past false r0 ((p :: ps).map decodeNat) ((m, false) :: cs) =
                false := by
              simp only [List.map_cons, pass2Aux]
              change ((isDiag || false || (!false && !decide (decodeNat p < r0))) && _) = false
              simp [hdiagF, hlt]
            simp only [hlt, ↓reduceIte] at hpre
            refine ⟨v₇, st xRem wRem [] [] (ps.map delimit).flatten [] (encodeRow cs)
              (List.replicate d' true) (List.replicate d2' true) (encodeNat r0) [] [],
              ?_, fun h => by rw [hp2] at h; cases h⟩
            rw [hp2]
            simp only [Bool.false_eq_true, ↓reduceIte]
            change RunLe prog _
              ⟨some (.p2 false past), v,
                st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
                  (m :: false :: encodeRow cs) (List.replicate d true) (List.replicate d2 true)
                  (encodeNat r0) [] []⟩ _
            exact hpre.mono (by
              simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
                List.length_reverse, MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
                Nat.add_mul]
              nlinarith)
          · have hp2 : pass2Aux d past false r0 ((p :: ps).map decodeNat) ((m, false) :: cs) =
                pass2Aux d' past' false r0 (ps.map decodeNat) cs := by
              simp only [List.map_cons, pass2Aux]
              change ((isDiag || false || (!false && !decide (decodeNat p < r0))) && _) = _
              simp [hdiagF, hlt, d', past']
            simp only [hlt, ↓reduceIte] at hpre
            obtain ⟨v', S, h8, h8ok⟩ := ih d' d2' past' cs hlen' v₇
            refine ⟨v', S, ?_, fun h => ?_⟩
            · rw [hp2]
              change RunLe prog _
                ⟨some (.p2 false past), v,
                  st xRem wRem [] [] (delimit p ++ (ps.map delimit).flatten) []
                    (m :: false :: encodeRow cs) (List.replicate d true) (List.replicate d2 true)
                    (encodeNat r0) [] []⟩ _
              exact (hpre.trans h8).mono (by
                simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
                  List.length_reverse, MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
                  Nat.add_mul]
                nlinarith)
            · rw [hp2] at h
              obtain ⟨d₁, d₂, hdd', rfl⟩ := h8ok h
              exact ⟨d₁, d₂, hdd'.trans hdd, rfl⟩

private def rowsRawCheck (v : ℕ) (rowsRaw w : List Bool) : Bool :=
  match bitDecode (α := List (List ℕ)) rowsRaw, decodeMat w with
  | some rows, some A => rowsOk v rows A
  | _, _ => false

private theorem rows_run (B : ℕ) (vIdx : ℕ) (xRem wRem : List Bool)
    (hB : vIdx + xRem.length ≤ B) (v : Bool) :
    ∃ v' S, RunLe prog (xRem.length * (3 * B + 30) + 2 * wRem.length + 10)
      ⟨some .rowLoop, v,
        st xRem wRem [] [] [] [] [] (List.replicate vIdx true) [] [] [] []⟩
      ⟨some (if rowsRawCheck vIdx xRem wRem then .yes else .no), v', S⟩ := by
  cases hxEq : xRem with
  | nil =>
    cases wRem with
    | nil =>
      have hrc : rowsRawCheck vIdx [] [] = true := rfl
      refine ⟨true, st [] [] [] [] [] [] [] (List.replicate vIdx true) [] [] [] [],
        (Run.single ?_).le (by simp)⟩
      simp [prog, TM2.stepAux, st, hrc]
    | cons bw wRems =>
      have hrc : rowsRawCheck vIdx [] (bw :: wRems) = false := by
        unfold rowsRawCheck
        have h0 : bitDecode (α := List (List ℕ)) [] = some [] := rfl
        rw [h0]
        cases hw : decodeMat (bw :: wRems) with
        | none => rfl
        | some A =>
          cases A with
          | nil =>
            unfold decodeMat at hw
            obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
            have hfor := List.mapM_eq_some_iff_forall₂.mp hm
            cases hfor
            have := blocks_decode_sound hb
            simp at this
          | cons _ _ => rfl
      refine ⟨false, st [] (bw :: wRems) [] [] [] [] [] (List.replicate vIdx true) [] [] [] [],
        (Run.single ?_).le (by omega)⟩
      simp [prog, TM2.stepAux, st, hrc]
  | cons bx xRems =>
    have hB_cons : vIdx + (bx :: xRems).length ≤ B := by rw [← hxEq]; exact hB
    cases wRem with
    | nil =>
      have hrc : rowsRawCheck vIdx (bx :: xRems) [] = false := by
        unfold rowsRawCheck
        have h0 : decodeMat [] = some [] := rfl
        rw [h0]
        cases hx : bitDecode (α := List (List ℕ)) (bx :: xRems) with
        | none => rfl
        | some rows =>
          cases rows with
          | nil =>
            change (undelimitBlocks (bx :: xRems)).bind (List.mapM bitDecode) = some [] at hx
            obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
            have hfor := List.mapM_eq_some_iff_forall₂.mp hm
            cases hfor
            have := blocks_decode_sound hb
            simp at this
          | cons _ _ => rfl
      refine ⟨false, st (bx :: xRems) [] [] [] [] [] [] (List.replicate vIdx true) [] [] [] [],
        (Run.single ?_).le (by omega)⟩
      simp [prog, TM2.stepAux, st, hrc]
    | cons bw wRems =>
      have h1 : Run prog 1
          ⟨some .rowLoop, v,
            st (bx :: xRems) (bw :: wRems) [] [] [] [] [] (List.replicate vIdx true) [] [] [] []⟩
          ⟨some .readX, true,
            st (bx :: xRems) (bw :: wRems) [] [] [] [] [] (List.replicate vIdx true) [] [] [] []⟩ :=
        Run.single (by simp [prog, TM2.stepAux, st])
      cases hux : undelimit (bx :: xRems) with
      | none =>
        have hrc : rowsRawCheck vIdx (bx :: xRems) (bw :: wRems) = false := by
          unfold rowsRawCheck
          rw [decode_list_none_of_undelimit_none (by simp) hux]
        obtain ⟨v', S, h2⟩ := Block.run_none (M := prog) (a := .xRem) (b := .buf)
          (d := some) (g := id) (self := .readX) (good := .revX) (bad := .no) rfl (by decide)
          id (fun _ => rfl) (bx :: xRems) true
          (st (bx :: xRems) (bw :: wRems) [] [] [] [] [] (List.replicate vIdx true) [] [] [] [])
          (by simp [st]) hux
        refine ⟨v', S, ?_⟩
        simp only [hrc, Bool.false_eq_true, ↓reduceIte]
        exact ((h1.le le_rfl).trans h2).mono (by simp [Nat.mul_add]; omega)
      | some prX =>
        obtain ⟨rawRow, xRest⟩ := prX
        have heX := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hux
        have hlenX_lt : xRest.length < xRem.length := by
          rw [hxEq]
          have := congrArg List.length heX
          simp only [List.length_cons, List.length_append, length_delimit] at this ⊢
          omega
        have hxlen : (bx :: xRems).length = 2 * rawRow.length + 1 + xRest.length := by
          rw [heX, List.length_append, length_delimit]
        obtain ⟨S₂, h2, h2x, h2b, h2k⟩ := Block.run_delimit (M := prog) (a := .xRem) (b := .buf)
          (d := some) (g := id) (self := .readX) (good := .revX) (bad := .no) rfl (by decide)
          id (fun _ => rfl) rawRow xRest true
          (st (delimit rawRow ++ xRest) (bw :: wRems) [] [] [] [] []
            (List.replicate vIdx true) [] [] [] [])
          (by simp [st])
        have hS₂ : S₂ = st xRest (bw :: wRems) rawRow.reverse [] [] [] []
            (List.replicate vIdx true) [] [] [] [] := by
          funext k; cases k
          · exact h2x
          · exact h2k .wRem (by decide) (by decide)
          · simpa [st] using h2b
          · exact h2k .row1 (by decide) (by decide)
          · exact h2k .row2 (by decide) (by decide)
          · exact h2k .w1 (by decide) (by decide)
          · exact h2k .w2 (by decide) (by decide)
          · exact h2k .diag (by decide) (by decide)
          · exact h2k .diag2 (by decide) (by decide)
          · exact h2k .rstar (by decide) (by decide)
          · exact h2k .cur (by decide) (by decide)
          · exact h2k .rcmp (by decide) (by decide)
        rw [hS₂] at h2
        obtain ⟨S₃, h3, h3b, h3r1, h3r2, h3k⟩ := splitB_run (M := prog) (a := .buf) (b := .row1)
          (c := .row2) (d := some) (gb := id) (gc := id) (self := .revX) (next := .readW)
          rfl (by decide) (by decide) (by decide) id (fun _ => rfl) rawRow.reverse [] false
          (st xRest (bw :: wRems) rawRow.reverse [] [] [] []
            (List.replicate vIdx true) [] [] [] []) rfl (by simp [st])
        have hS₃ : S₃ = st xRest (bw :: wRems) [] rawRow rawRow [] []
            (List.replicate vIdx true) [] [] [] [] := by
          funext k; cases k
          · exact h3k .xRem (by decide) (by decide) (by decide)
          · exact h3k .wRem (by decide) (by decide) (by decide)
          · exact h3b
          · simpa [st] using h3r1
          · simpa [st] using h3r2
          · exact h3k .w1 (by decide) (by decide) (by decide)
          · exact h3k .w2 (by decide) (by decide) (by decide)
          · exact h3k .diag (by decide) (by decide) (by decide)
          · exact h3k .diag2 (by decide) (by decide) (by decide)
          · exact h3k .rstar (by decide) (by decide) (by decide)
          · exact h3k .cur (by decide) (by decide) (by decide)
          · exact h3k .rcmp (by decide) (by decide) (by decide)
        rw [hS₃] at h3
        cases huw : undelimit (bw :: wRems) with
        | none =>
          have hrc : rowsRawCheck vIdx (bx :: xRems) (bw :: wRems) = false := by
            unfold rowsRawCheck decodeMat undelimitBlocks
            simp [undelimitBlocksAux, huw]
          obtain ⟨v', S, h4⟩ := Block.run_none (M := prog) (a := .wRem) (b := .buf)
            (d := some) (g := id) (self := .readW) (good := .revW) (bad := .no) rfl (by decide)
            id (fun _ => rfl) (bw :: wRems) false
            (st xRest (bw :: wRems) [] rawRow rawRow [] [] (List.replicate vIdx true) [] [] [] [])
            (by simp [st]) huw
          rw [heX] at h1
          have htot := (((h1.trans h2).trans h3).le le_rfl).trans h4
          rw [← heX] at htot
          refine ⟨v', S, ?_⟩
          simp only [hrc, Bool.false_eq_true, ↓reduceIte]
          exact htot.mono (by simp only [List.length_reverse]; nlinarith)
        | some prW =>
          obtain ⟨wRow, wRest⟩ := prW
          have heW := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp huw
          have hwlen : (bw :: wRems).length = 2 * wRow.length + 1 + wRest.length := by
            rw [heW, List.length_append, length_delimit]
          obtain ⟨S₄, h4, h4w, h4b, h4k⟩ := Block.run_delimit (M := prog) (a := .wRem) (b := .buf)
            (d := some) (g := id) (self := .readW) (good := .revW) (bad := .no) rfl (by decide)
            id (fun _ => rfl) wRow wRest false
            (st xRest (delimit wRow ++ wRest) [] rawRow rawRow [] []
              (List.replicate vIdx true) [] [] [] [])
            (by simp [st])
          have hS₄ : S₄ = st xRest wRest wRow.reverse rawRow rawRow [] []
              (List.replicate vIdx true) [] [] [] [] := by
            funext k; cases k
            · exact h4k .xRem (by decide) (by decide)
            · exact h4w
            · simpa [st] using h4b
            · exact h4k .row1 (by decide) (by decide)
            · exact h4k .row2 (by decide) (by decide)
            · exact h4k .w1 (by decide) (by decide)
            · exact h4k .w2 (by decide) (by decide)
            · exact h4k .diag (by decide) (by decide)
            · exact h4k .diag2 (by decide) (by decide)
            · exact h4k .rstar (by decide) (by decide)
            · exact h4k .cur (by decide) (by decide)
            · exact h4k .rcmp (by decide) (by decide)
          rw [hS₄] at h4
          obtain ⟨S₅, h5, h5b, h5w1, h5w2, h5k⟩ := splitB_run (M := prog) (a := .buf) (b := .w1)
            (c := .w2) (d := some) (gb := id) (gc := id) (self := .revW)
            (next := .p1 false false false) rfl (by decide) (by decide) (by decide) id
            (fun _ => rfl) wRow.reverse [] false
            (st xRest wRest wRow.reverse rawRow rawRow [] []
              (List.replicate vIdx true) [] [] [] []) rfl (by simp [st])
          have hS₅ : S₅ = st xRest wRest [] rawRow rawRow wRow wRow
              (List.replicate vIdx true) [] [] [] [] := by
            funext k; cases k
            · exact h5k .xRem (by decide) (by decide) (by decide)
            · exact h5k .wRem (by decide) (by decide) (by decide)
            · exact h5b
            · exact h5k .row1 (by decide) (by decide) (by decide)
            · exact h5k .row2 (by decide) (by decide) (by decide)
            · simpa [st] using h5w1
            · simpa [st] using h5w2
            · exact h5k .diag (by decide) (by decide) (by decide)
            · exact h5k .diag2 (by decide) (by decide) (by decide)
            · exact h5k .rstar (by decide) (by decide) (by decide)
            · exact h5k .cur (by decide) (by decide) (by decide)
            · exact h5k .rcmp (by decide) (by decide) (by decide)
          rw [hS₅] at h5
          rw [heX, heW] at h1
          rw [heW] at h2 h3
          have hsetup := (((h1.trans h2).trans h3).trans h4).trans h5
          have hdecX : bitDecode (α := List (List ℕ)) (bx :: xRems) =
              (bitDecode (α := List ℕ) rawRow).bind fun r =>
                (bitDecode (α := List (List ℕ)) xRest).map (r :: ·) := by
            rw [heX, decode_list_delimit]
          have hdecW : decodeMat (bw :: wRems) =
              (decodeRow wRow).bind fun cs => (decodeMat wRest).map (cs :: ·) := by
            rw [heW, MatrixCheck.decodeMat_delimit]
          have hp1 := pass1_run xRest wRest rawRow wRow vIdx 0 false none false [] rfl
            rawRow wRow false
          cases h1res : pass1Check vIdx false none rawRow wRow with
          | none =>
            simp only [h1res] at hp1
            obtain ⟨v', S, hp1⟩ := hp1
            have hrc : rowsRawCheck vIdx (bx :: xRems) (bw :: wRems) = false := by
              unfold rowsRawCheck
              rw [hdecX, hdecW]
              cases hrx : bitDecode (α := List ℕ) rawRow with
              | none => rfl
              | some rs =>
                cases hrw : decodeRow wRow with
                | none => simp
                | some cs =>
                  have hp1n : pass1Aux vIdx false none rs cs = none := by
                    simpa [pass1Check, hrx, hrw] using h1res
                  cases bitDecode (α := List (List ℕ)) xRest <;> cases decodeMat wRest <;>
                    simp [rowsOk, rowOk, hp1n]
            have htot := (hsetup.le le_rfl).trans hp1
            rw [← heX, ← heW] at htot
            refine ⟨v', S, ?_⟩
            simp only [hrc, Bool.false_eq_true, ↓reduceIte]
            exact htot.mono (by simp only [List.length_reverse]; nlinarith)
          | some sr =>
            rcases sr with ⟨selfM, r0⟩
            simp only [h1res] at hp1
            obtain ⟨v₆, d', d2', hdd', hp1⟩ := hp1
            have hrest_ex : ∃ rs cs, bitDecode (α := List ℕ) rawRow = some rs ∧
                decodeRow wRow = some cs ∧ pass1Aux vIdx false none rs cs = some (selfM, r0) := by
              unfold pass1Check at h1res
              cases hrx : bitDecode (α := List ℕ) rawRow with
              | none => simp [hrx] at h1res
              | some rs =>
                cases hrw : decodeRow wRow with
                | none => simp [hrx, hrw] at h1res
                | some cs =>
                  simp only [hrx, hrw] at h1res
                  exact ⟨rs, cs, rfl, rfl, h1res⟩
            obtain ⟨rs, cs, hrx, hrw, hp1ok⟩ := hrest_ex
            obtain ⟨h1len, pIdx, hp_lt, -, -, -, hr0_eq⟩ := (pass1Aux_some_iff ..).mp hp1ok
            have hwRow_eq : wRow = encodeRow cs := (decodeRow_eq_some_iff wRow cs).mp hrw
            have hrx' := hrx
            rw [decode_list_nat] at hrx'
            obtain ⟨ps, hps_blk, hps_map⟩ := Option.map_eq_some_iff.mp hrx'
            have hrawRow_eq : rawRow = (ps.map delimit).flatten := blocks_decode_sound hps_blk
            have hps_len : ps.length = cs.length := by
              have := congrArg List.length hps_map
              simp only [List.length_map] at this
              omega
            have hr0_size : r0.size ≤ rawRow.length := by
              have hp_ps : pIdx < ps.length := by omega
              have hmem : ps[pIdx] ∈ ps := List.getElem_mem hp_ps
              have hval : decodeNat ps[pIdx] = r0 := by
                rw [hr0_eq, ← hps_map, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by simpa using hp_ps), List.getElem_map]
                rfl
              rw [hrawRow_eq, ← hval]
              exact decodeNat_size_le_of_mem hmem
            obtain ⟨v₇, S₇, h7, h7d2, h7d, h7k⟩ := moveB_run (M := prog) (a := .diag2) (b := .diag)
              (d := some) (g := id) (self := .p1Rest selfM) (next := .p2 selfM false)
              rfl (by decide) (List.replicate d2' true) (List.replicate d2' true) [] v₆
              (st xRest wRest [] [] rawRow [] wRow (List.replicate d' true)
                (List.replicate d2' true) (encodeNat r0) [] [])
              (by simp [st]) rfl rfl
            have hS₇ : S₇ = st xRest wRest [] [] rawRow [] wRow (List.replicate vIdx true) []
                (encodeNat r0) [] [] := by
              funext k; cases k
              · exact h7k .xRem (by decide) (by decide)
              · exact h7k .wRem (by decide) (by decide)
              · exact h7k .buf (by decide) (by decide)
              · exact h7k .row1 (by decide) (by decide)
              · exact h7k .row2 (by decide) (by decide)
              · exact h7k .w1 (by decide) (by decide)
              · exact h7k .w2 (by decide) (by decide)
              · rw [h7d]
                simp only [st, List.map_id, List.reverse_replicate, ← List.replicate_add]
                congr 1; omega
              · exact h7d2
              · exact h7k .rstar (by decide) (by decide)
              · exact h7k .cur (by decide) (by decide)
              · exact h7k .rcmp (by decide) (by decide)
            rw [hS₇] at h7
            obtain ⟨v₈, S₈, h8, h8ok⟩ := pass2_run xRest wRest vIdx 0 false selfM r0 ps cs
              hps_len v₇
            rw [← hrawRow_eq, ← hwRow_eq] at h8
            cases h2res : pass2Aux vIdx false selfM r0 (ps.map decodeNat) cs with
            | false =>
              simp only [h2res, Bool.false_eq_true, ↓reduceIte] at h8
              have hrc : rowsRawCheck vIdx (bx :: xRems) (bw :: wRems) = false := by
                have h2rs : pass2Aux vIdx false selfM r0 rs cs = false := hps_map ▸ h2res
                unfold rowsRawCheck
                rw [hdecX, hdecW, hrx, hrw]
                cases bitDecode (α := List (List ℕ)) xRest <;> cases decodeMat wRest <;>
                  simp [rowsOk, rowOk, hp1ok, h2rs]
              have htot := (((hsetup.le le_rfl).trans hp1).trans (h7.le le_rfl)).trans h8
              rw [← heX, ← heW] at htot
              refine ⟨v₈, S₈, ?_⟩
              simp only [hrc, Bool.false_eq_true, ↓reduceIte]
              exact htot.mono (by
                simp only [List.length_reverse, List.length_replicate]
                nlinarith)
            | true =>
              simp only [h2res, ↓reduceIte] at h8
              obtain ⟨d₁, d₂, hdd12, rfl⟩ := h8ok h2res
              obtain ⟨v₉, h9⟩ := drainRstar_run xRest wRest (List.replicate d₁ true)
                (List.replicate d₂ true) (encodeNat r0) v₈
              obtain ⟨v₁₀, S₁₀, h10, h10d2, h10d, h10k⟩ := moveB_run (M := prog) (a := .diag2)
                (b := .diag) (d := some) (g := id) (self := .p2NextDiag) (next := .p2PushDiag)
                rfl (by decide) (List.replicate d₂ true) (List.replicate d₂ true) [] v₉
                (st xRest wRest [] [] [] [] [] (List.replicate d₁ true)
                  (List.replicate d₂ true) [] [] [])
                (by simp [st]) rfl rfl
              have hS₁₀ : S₁₀ = st xRest wRest [] [] [] [] [] (List.replicate vIdx true) []
                  [] [] [] := by
                funext k; cases k
                · exact h10k .xRem (by decide) (by decide)
                · exact h10k .wRem (by decide) (by decide)
                · exact h10k .buf (by decide) (by decide)
                · exact h10k .row1 (by decide) (by decide)
                · exact h10k .row2 (by decide) (by decide)
                · exact h10k .w1 (by decide) (by decide)
                · exact h10k .w2 (by decide) (by decide)
                · rw [h10d]
                  simp only [st, List.map_id, List.reverse_replicate, ← List.replicate_add]
                  congr 1; omega
                · exact h10d2
                · exact h10k .rstar (by decide) (by decide)
                · exact h10k .cur (by decide) (by decide)
                · exact h10k .rcmp (by decide) (by decide)
              rw [hS₁₀] at h10
              have h11 : Run prog 1
                  ⟨some .p2PushDiag, v₁₀,
                    st xRest wRest [] [] [] [] [] (List.replicate vIdx true) [] [] [] []⟩
                  ⟨some .rowLoop, v₁₀,
                    st xRest wRest [] [] [] [] []
                      (List.replicate (vIdx + 1) true) [] [] [] []⟩ := by
                apply Run.single
                simp only [prog, TM2.stepAux, st, List.replicate_succ, TM2.Cfg.mk.injEq, true_and]
                funext k; cases k <;> rfl
              have hB' : (vIdx + 1) + xRest.length ≤ B := by omega
              obtain ⟨v', S', h12⟩ := rows_run B (vIdx + 1) xRest wRest hB' v₁₀
              have hrc_eq : rowsRawCheck vIdx (bx :: xRems) (bw :: wRems) =
                  rowsRawCheck (vIdx + 1) xRest wRest := by
                have h2rs : pass2Aux vIdx false selfM r0 rs cs = true := hps_map ▸ h2res
                unfold rowsRawCheck
                rw [hdecX, hdecW, hrx, hrw]
                cases bitDecode (α := List (List ℕ)) xRest <;> cases decodeMat wRest <;>
                  simp [rowsOk, rowOk, hp1ok, h2rs]
              have htot := ((((((hsetup.le le_rfl).trans hp1).trans (h7.le le_rfl)).trans
                h8).trans (h9.le le_rfl)).trans (h10.le le_rfl)).trans
                ((h11.le le_rfl).trans h12)
              rw [← heX, ← heW] at htot
              refine ⟨v', S', ?_⟩
              rw [hrc_eq]
              exact htot.mono (by
                simp only [List.length_reverse, List.length_replicate,
                  MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
                nlinarith)
termination_by xRem.length
decreasing_by
  exact hlenX_lt

private abbrev comp : Cslib.Complexity.Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [.xRem, .wRem, .buf, .row1, .row2, .w1, .w2, .diag, .diag2, .rstar, .cur, .rcmp]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private theorem polyCheckRows : MetaMathlibExt.ComplexityTheory.IsPolyTime
    (fun q : List Bool × List Bool => checkRows q.1 q.2) := by
  apply Cslib.Complexity.Host.isPolyTime_verifier (c := comp)
    (cX := K.xRem) (cW := .wRem) (gX := id) (gW := id)
    (start := .rowLoop) (yes := .yes) (no := .no) checkRows
    (Polynomial.C 40 * (Polynomial.X + 1) ^ 2) (by decide) (by decide) rfl rfl
  intro x w
  have hi : update (update (fun _ : K => ([] : List Bool)) .xRem (x.map id)) .wRem (w.map id) =
      st x w [] [] [] [] [] [] [] [] [] [] := by
    funext k; cases k <;> simp [st]
  rw [hi]
  obtain ⟨v', S', hr⟩ := rows_run x.length 0 x w (by omega) false
  refine ⟨v', S', ?_⟩
  exact hr.mono (by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, pow_two]
    nlinarith)

end RowCheck

/-! ### Putting the verifier together -/

private def verify (q : List Bool × List Bool) : Bool :=
  (CountCheck.checkCount q.1 && MatrixCheck.checkMatrix q.2) &&
    RowCheck.checkRows (Cslib.Complexity.PolynomialEncoding.StreamScan.field false true q.1) q.2

private theorem polyVerify : MetaMathlibExt.ComplexityTheory.IsPolyTime verify :=
  Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair
      CountCheck.polyCheckCount MatrixCheck.polyCheckMatrix)
    ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyField false true).map_fst.comp
      RowCheck.polyCheckRows)

private theorem verify_iff (x : List Bool) :
    stableRoommatesWithTiesDec x = true ↔
      ∃ w : List Bool, w.length ≤ 2 * x.length ∧ verify (x, w) = true := by
  classical
  constructor
  · intro hx
    cases hd : MetaMathlibExt.BitstringEncoding.bitDecode
        (α := StableRoommatesWithTiesInstance) x with
    | none => simp [stableRoommatesWithTiesDec, hd] at hx
    | some i =>
      simp only [stableRoommatesWithTiesDec, hd, decide_eq_true_eq] at hx
      obtain ⟨hw, hfeas⟩ := hx
      obtain ⟨A, hlen_i, hmat, hrows⟩ := (spec_iff i).mp ⟨hw, hfeas⟩
      obtain ⟨hAsq, -⟩ := (matOk_iff A).mp hmat
      obtain ⟨hrowLen, -⟩ := (rowsOk_iff i.2 A).mp hrows
      have hAlen : A.length = i.1 := hrowLen.symm.trans hlen_i
      have hAsq' : ∀ r ∈ A, r.length = i.1 := fun r hr => (hAsq r hr).trans hAlen
      refine ⟨encodeMat A, ?_, ?_⟩
      · have hwl := encodeMat_length_square A i.1 hAlen hAsq'
        have hxl := wellFormed_input_length_lb x i hd hw
        rw [hwl]
        nlinarith
      · obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hd
        change some (Computability.decodeNat p) = some i.1 at hp
        have hpn : Computability.decodeNat p = i.1 := Option.some.inj hp
        have hr_copy := hr
        change (MetaMathlibExt.BitstringEncoding.undelimitBlocks r).bind
          (List.mapM MetaMathlibExt.BitstringEncoding.bitDecode) = some i.2 at hr_copy
        obtain ⟨rawRows, hraw, hmap⟩ := Option.bind_eq_some_iff.mp hr_copy
        have hrawLen : rawRows.length = i.2.length :=
          (List.mapM_eq_some_iff_forall₂.mp hmap).length_eq
        have hcnt : CountCheck.checkCount (MetaMathlibExt.BitstringEncoding.delimit p ++ r) =
            true := by
          simp only [CountCheck.checkCount, MetaMathlibExt.BitstringEncoding.undelimit_delimit,
            hraw, decide_eq_true_eq]
          omega
        have hmatc : MatrixCheck.checkMatrix (encodeMat A) = true := by
          simp [MatrixCheck.checkMatrix, decodeMat_encodeMat, hmat]
        have hrowsc : RowCheck.checkRows
            (Cslib.Complexity.PolynomialEncoding.StreamScan.field false true
              (MetaMathlibExt.BitstringEncoding.delimit p ++ r))
            (encodeMat A) = true := by
          simp [RowCheck.checkRows, Cslib.Complexity.PolynomialEncoding.StreamScan.field_delimit,
            hr, decodeMat_encodeMat, hrows]
        simp [verify, hcnt, hmatc, hrowsc]
  · rintro ⟨w, -, hv⟩
    simp only [verify, Bool.and_eq_true] at hv
    obtain ⟨⟨hcnt, hmatc⟩, hrowsc⟩ := hv
    unfold CountCheck.checkCount at hcnt
    cases hu : MetaMathlibExt.BitstringEncoding.undelimit x with
    | none => simp [hu] at hcnt
    | some pr =>
      obtain ⟨p, r⟩ := pr
      have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      subst x
      simp only [hu] at hcnt
      cases hraw : MetaMathlibExt.BitstringEncoding.undelimitBlocks r with
      | none => simp [hraw] at hcnt
      | some rawRows =>
        simp only [hraw, decide_eq_true_eq] at hcnt
        unfold MatrixCheck.checkMatrix at hmatc
        cases hdw : decodeMat w with
        | none => simp [hdw] at hmatc
        | some A =>
          simp only [hdw] at hmatc
          simp only [RowCheck.checkRows,
            Cslib.Complexity.PolynomialEncoding.StreamScan.field_delimit, Bool.false_eq_true,
            ↓reduceIte, List.nil_append, hdw] at hrowsc
          cases hdr : MetaMathlibExt.BitstringEncoding.bitDecode (α := List (List ℕ)) r with
          | none => simp [hdr] at hrowsc
          | some rows =>
            simp only [hdr] at hrowsc
            have hrowsLen : rows.length = rawRows.length := by
              change (MetaMathlibExt.BitstringEncoding.undelimitBlocks r).bind
                (List.mapM MetaMathlibExt.BitstringEncoding.bitDecode) = some rows at hdr
              rw [hraw, Option.bind_some] at hdr
              exact (List.mapM_eq_some_iff_forall₂.mp hdr).length_eq.symm
            have hdx : MetaMathlibExt.BitstringEncoding.bitDecode
                (α := StableRoommatesWithTiesInstance)
                (MetaMathlibExt.BitstringEncoding.delimit p ++ r) =
                some (Computability.decodeNat p, rows) := by
              unfold MetaMathlibExt.BitstringEncoding.bitDecode
                MetaMathlibExt.BitstringEncoding.instProd
              have hp : MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ) p =
                  some (Computability.decodeNat p) := rfl
              simp [MetaMathlibExt.BitstringEncoding.undelimit_delimit, hp, hdr]
            simp only [stableRoommatesWithTiesDec, hdx, decide_eq_true_eq]
            exact (spec_iff (Computability.decodeNat p, rows)).mpr
              ⟨A, hrowsLen.trans hcnt, hmatc, hrowsc⟩

/-- **STABLE ROOMMATES WITH TIES (weak stability, complete lists) belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem stableRoommatesWithTies_mem_NP :
    stableRoommatesWithTiesDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 2 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using verify_iff x

end MetaMathlibExt.Complexity.NPComplete.StableRoommatesWithTies
