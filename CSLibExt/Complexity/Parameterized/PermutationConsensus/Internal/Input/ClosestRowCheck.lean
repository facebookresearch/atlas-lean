/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestCanonicalMember
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListCount
public import Mathlib.Data.List.Perm.Subperm

@[expose] public section

/-! # Checking a single canonical row against a unary degree -/

namespace Cslib.Complexity.ClosestRowCheck

open Turing Function Computability
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BinaryNatEncoding (length_encodeNat)
open PolynomialEncoding ClosestValidityTools

set_option autoImplicit false

/- Row and iteration counters, plus the pinned count and membership workspaces. -/
inductive K | degree | fuel | temp | count (k : ListCount.K) | mem (k : ClosestCanonicalMember.K)
  deriving DecidableEq

instance : Fintype K where
  elems := {.degree, .fuel, .temp} ∪ Finset.univ.image K.count ∪ Finset.univ.image K.mem
  complete k := by cases k <;> simp

/- Count the row, duplicate the degree, and test membership of each target in order. -/
inductive Lab | copyRow | restoreRow | count (l : ListCount.Lab) | copyDegree | restoreDegree
  | loop | inc | back | mem (l : ClosestCanonicalMember.Lab) | clean | good | bad
  deriving DecidableEq, Fintype

/- The original canonical row, preserved on success. -/
abbrev rowStack : K := .mem .source

abbrev query : K := .mem ClosestCanonicalMember.target
abbrev left : K := .count .count

def countEmb : SEmb (fun _ : ListCount.K => Bool) (fun _ : K => Bool) where
  e := K.count
  inj _ _ h := K.count.inj h
  ι _ := Equiv.refl Bool

def memEmb : SEmb (fun _ : ClosestCanonicalMember.K => Bool) (fun _ : K => Bool) where
  e := K.mem
  inj _ _ h := K.mem.inj h
  ι _ := Equiv.refl Bool

def countLabel : ListCount.Lab → Lab
  | .good => .copyDegree
  | .bad => .bad
  | l => .count l

def memLabel : ClosestCanonicalMember.Lab → Lab
  | .done true => .loop
  | .done false => .bad
  | l => .mem l

/- Only physical row-frame counters drive the loop. Decoded input letters are never counters. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copyRow => moveB rowStack .temp some id .copyRow .restoreRow
  | .restoreRow => splitB .temp rowStack (.count .input) some id id .restoreRow (.count .loop)
  | .count l => mapS countEmb countLabel (ListCount.prog l)
  | .copyDegree => moveB .degree .temp some id .copyDegree .restoreDegree
  | .restoreDegree => splitB .temp .degree .fuel some id id .restoreDegree .loop
  | .loop => .peek .fuel (fun _ o => o.isSome) <| .branch id
      (.pop .fuel (fun v _ => v) <| .pop left (fun _ o => o.isSome) <|
        .goto fun ok => if ok then .inc else .bad)
      (.peek left (fun _ o => o.isSome) <| .goto fun more => if more then .bad else .clean)
  | .inc => ClosestBinarySucc.carry query .temp .inc .back
  | .back => moveB .temp query some id .back (.mem .copy)
  | .mem l => mapS memEmb memLabel (ClosestCanonicalMember.prog l)
  | .clean => cleanS [query] .clean .good
  | .good | .bad => .halt

private theorem embeds_count : Embeds countEmb countLabel ListCount.prog prog := by
  intro l
  cases l with
  | loop | block | bump | clear => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private theorem embeds_mem : Embeds memEmb memLabel ClosestCanonicalMember.prog prog := by
  intro l
  cases l with
  | copy | restore | loop | split | order | clear => exact Or.inl rfl
  | done => exact Or.inr rfl

/- The row and degree remain fixed; counters, the count input, and query are explicit. -/
def st (row : List Bool) (d n c : ℕ) (p q : List Bool) : K → List Bool
  | .degree => cnt true d
  | .fuel => cnt true n
  | .temp => []
  | .count k => ListCount.st p [] (cnt true c) k
  | .mem k => ClosestCanonicalMember.st row [] [] q k

/- Clean call convention: only the canonical row and unary degree are populated. -/
abbrev clean (row : List ℕ) (d : ℕ) : K → List Bool := st (bitEncode row) d 0 0 [] []

private theorem setup (row : List ℕ) (d : ℕ) (v : Bool) :
    RunLe prog (6 * (bitEncode row).length + 2 * d + 5)
      ⟨some .copyRow, v, clean row d⟩
      ⟨some .loop, false, st (bitEncode row) d d row.length [] []⟩ := by
  let w := bitEncode row
  have copy := copy_run (M := prog) (a := rowStack) (b := K.count .input) (t := K.temp)
    (first := .copyRow) (second := .restoreRow) (next := .count .loop)
    rfl rfl (by decide) (by decide) (by decide) (clean row d) v rfl
  have hcopy : update (clean row d) (.count .input)
      (clean row d rowStack ++ clean row d (.count .input)) = st w d 0 0 w [] := by
    funext k
    cases k with
    | count k => cases k <;> simp [clean, st, w, ListCount.st, ClosestCanonicalMember.st]
    | degree | fuel | temp | mem k => rfl
  rw [hcopy] at copy
  have count := embed_to (M := prog) embeds_count
    (ListCount.run_some (bitDecode_bitEncode row) [] false)
    (s := st w d 0 0 w []) (q := st w d 0 row.length [] [])
    (by intro k; simp [countEmb, st, w])
    (by intro k; simp [countEmb, st])
    (by intro k hk; cases k with | count k => exact (hk k rfl).elim | _ => rfl)
  have copyDegree := copy_run (M := prog) (a := K.degree) (b := K.fuel) (t := K.temp)
    (first := .copyDegree) (second := .restoreDegree) (next := .loop)
    rfl rfl (by decide) (by decide) (by decide) (st w d 0 row.length [] []) false rfl
  have hd : update (st w d 0 row.length [] []) .fuel
      (st w d 0 row.length [] [] .degree ++ st w d 0 row.length [] [] .fuel) =
      st w d d row.length [] [] := by
    funext k
    cases k <;> simp [st]
  rw [hd] at copyDegree
  exact ((copy.trans count).trans copyDegree).mono (by
    simp only [clean, st, ClosestCanonicalMember.st, List.length_replicate]; omega)

/- The remaining two counters must match, and each target must occur at least once. -/
def check (row : List ℕ) (i n c : ℕ) : Bool :=
  decide (n = c) && (List.range' (i + 1) n).all (fun k => decide (k ∈ row))

private theorem check_succ (row : List ℕ) (i n c : ℕ) :
    check row i (n + 1) (c + 1) = (decide (i + 1 ∈ row) && check row (i + 1) n c) := by
  change (decide (n + 1 = c + 1) && (decide (i + 1 ∈ row) && _)) = _
  rw [check]
  simp only [Nat.add_right_cancel_iff]
  cases decide (n = c) <;> cases decide (i + 1 ∈ row) <;> rfl

/- A single iteration fits this uniform bound for rows and targets bounded by `B`. -/
def tick (B : ℕ) : ℕ := 30 * (B + 1) ^ 2

private theorem iteration (row : List ℕ) (d n c i B : ℕ) (v : Bool)
    (hw : (bitEncode row).length ≤ B) (hc : row.length ≤ B) (hi : i + 1 ≤ B) :
    RunLe prog (tick B)
      ⟨some .loop, v, st (bitEncode row) d (n + 1) (c + 1) [] (encodeNat i)⟩
      ⟨some (if i + 1 ∈ row then .loop else .bad), false,
        st (bitEncode row) d n c [] (encodeNat (i + 1))⟩ := by
  let w := bitEncode row
  have first : RunLe prog 1 ⟨some .loop, v, st w d (n + 1) (c + 1) [] (encodeNat i)⟩
      ⟨some .inc, true, st w d n c [] (encodeNat i)⟩ := by
    apply (Run.single ?_).le le_rfl
    have he : update (update (st w d (n + 1) (c + 1) [] (encodeNat i)) .fuel (cnt true n))
          left (cnt true c) = st w d n c [] (encodeNat i) := by
      funext k
      cases k with
      | count k => cases k <;> rfl
      | degree | fuel | temp | mem k => rfl
    exact congrArg (fun s => (⟨some Lab.inc, true, s⟩ : TM2.Cfg _ Lab Bool)) he
  obtain ⟨v₁, inc⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := query) (t := K.temp)
    (self := .inc) (back := .back) (next := .mem .copy)
    rfl rfl (by decide) (st w d n c [] (encodeNat i)) true rfl i rfl
  have he : update (st w d n c [] (encodeNat i)) query (encodeNat (i + 1)) =
      st w d n c [] (encodeNat (i + 1)) := by
    funext k
    cases k with
    | mem k => cases k with
      | order k => cases k with
        | word k | work k => cases k <;> rfl
        | temp => rfl
      | source | scan | copyTmp | splitTmp => rfl
    | degree | fuel | temp | count k => rfl
  rw [he] at inc
  have agree : Agree memEmb (ClosestCanonicalMember.st w [] [] (encodeNat (i + 1)))
      (st w d n c [] (encodeNat (i + 1))) := by intro k; simp [memEmb, st]
  have mem := embed_to (M := prog) embeds_mem (ClosestCanonicalMember.run row (i + 1) v₁)
    agree agree (.refl _)
  have hmem : memLabel (.done (decide (i + 1 ∈ row))) =
      (if i + 1 ∈ row then .loop else .bad) := by
    by_cases h : i + 1 ∈ row <;> simp [h, memLabel]
  rw [hmem] at mem
  have hs (j : ℕ) : j.size ≤ j := by
    simpa only [length_encodeNat] using Karp.EmitSS.encodeNat_length_le j
  have hprod := Nat.mul_le_mul (show 3 * (i + 1).size + 10 ≤ 3 * B + 10 by
    have := hs (i + 1); omega) hc
  refine ((first.trans inc).trans mem).mono ?_
  unfold tick
  have hpos : i.size ≤ B := (hs i).trans (by omega)
  nlinarith

private theorem run_loop (row : List ℕ) (d n c i B : ℕ) (v : Bool)
    (hw : (bitEncode row).length ≤ B) (hc : row.length ≤ B) (hi : i + n ≤ B) :
    ∃ v' S, RunLe prog (tick B * n + B + 2)
      ⟨some .loop, v, st (bitEncode row) d n c [] (encodeNat i)⟩
      ⟨some (if check row i n c then .good else .bad), v', S⟩ ∧
      (check row i n c = true → S = clean row d) := by
  induction n generalizing c i v with
  | zero =>
    cases c with
    | zero =>
      have step : RunLe prog 1 ⟨some .loop, v, st (bitEncode row) d 0 0 [] (encodeNat i)⟩
          ⟨some .clean, false, st (bitEncode row) d 0 0 [] (encodeNat i)⟩ :=
        (Run.single rfl).le le_rfl
      have hr := ClosestValidityTools.clear_run (M := prog) (a := query)
        (self := .clean) (next := .good) rfl (st (bitEncode row) d 0 0 [] (encodeNat i)) false
      have he : update (st (bitEncode row) d 0 0 [] (encodeNat i)) query [] = clean row d := by
        funext k
        cases k with
        | mem k => cases k with
          | order k => cases k with
            | word k | work k => cases k <;> rfl
            | temp => rfl
          | source | scan | copyTmp | splitTmp => rfl
        | degree | fuel | temp | count k => rfl
      rw [he] at hr
      have hn : (encodeNat i).length ≤ B := (Karp.EmitSS.encodeNat_length_le i).trans (by omega)
      refine ⟨false, clean row d, (step.trans hr).mono ?_, fun _ => rfl⟩
      change 1 + ((encodeNat i).length + 1) ≤ _
      omega
    | succ c =>
      have step : RunLe prog 1 ⟨some .loop, v, st (bitEncode row) d 0 (c + 1) [] (encodeNat i)⟩
          ⟨some .bad, true, st (bitEncode row) d 0 (c + 1) [] (encodeNat i)⟩ :=
        (Run.single rfl).le le_rfl
      refine ⟨true, _, step.mono (by omega), ?_⟩
      simp [check]
  | succ n ih =>
    cases c with
    | zero =>
      have step : RunLe prog 1 ⟨some .loop, v, st (bitEncode row) d (n + 1) 0 [] (encodeNat i)⟩
          ⟨some .bad, false, st (bitEncode row) d n 0 [] (encodeNat i)⟩ := by
        apply (Run.single ?_).le le_rfl
        have he : update (update (st (bitEncode row) d (n + 1) 0 [] (encodeNat i)) .fuel
            (cnt true n)) left [] = st (bitEncode row) d n 0 [] (encodeNat i) := by
          funext k
          cases k with
          | count k => cases k <;> rfl
          | degree | fuel | temp | mem k => rfl
        exact congrArg (fun s => (⟨some Lab.bad, false, s⟩ : TM2.Cfg _ Lab Bool)) he
      refine ⟨false, _, step.mono (by omega), ?_⟩
      simp [check]
    | succ c =>
      have step := iteration row d n c i B v hw hc (by omega)
      rw [check_succ]
      by_cases h : i + 1 ∈ row
      · obtain ⟨v', S, hr, hp⟩ := ih c (i + 1) false (by omega)
        simp only [h, ite_true] at step
        simp only [h, decide_true, Bool.true_and]
        exact ⟨v', S, (step.trans hr).mono (by rw [Nat.mul_succ]; omega), hp⟩
      · simp only [h, ite_false] at step
        simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
        exact ⟨false, _, step.mono (by rw [Nat.mul_succ]; omega), by simp⟩

/- The exact row predicate tested by the scan. -/
theorem check_eq_perm (row : List ℕ) (d : ℕ) :
    check row 0 d row.length = decide (row.Perm (List.range' 1 d)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h, hm⟩
    have hn : (List.range' 1 d).Nodup := List.nodup_range'
    have sub : List.Subperm (List.range' 1 d) row := hn.subperm hm
    exact (sub.perm_of_length_le (by simpa using h.ge)).symm
  · intro hp
    refine ⟨by simpa using hp.length_eq.symm, fun k hk => ?_⟩
    exact hp.mem_iff.mpr hk

/- Check one row, with a bound uniform in an upper bound on its encoded length and the degree. -/
theorem run (row : List ℕ) (d B : ℕ) (v : Bool) (hw : (bitEncode row).length ≤ B) (hd : d ≤ B) :
    ∃ v' S, RunLe prog (tick B * d + (9 * B + 7)) ⟨some .copyRow, v, clean row d⟩
      ⟨some (if row.Perm (List.range' 1 d) then .good else .bad), v', S⟩ ∧
      (row.Perm (List.range' 1 d) → S = clean row d) := by
  have count := decoded_list_length_le (bitDecode_bitEncode row)
  obtain ⟨v', S, hr, hp⟩ := run_loop row d d row.length 0 B false hw (count.trans hw) (by omega)
  rw [check_eq_perm] at hr hp
  refine ⟨v', S, ?_, fun h => hp (by simp [h])⟩
  have hrun := ((setup row d v).trans hr).mono (B' := tick B * d + (9 * B + 7)) (by omega)
  simpa only [decide_eq_true_eq] using hrun

end Cslib.Complexity.ClosestRowCheck
