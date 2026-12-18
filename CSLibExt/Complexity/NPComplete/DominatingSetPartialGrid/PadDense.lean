/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
public import CSLibExt.Computability.Complexity.Host
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stage 1 polynomial-time machine: padding dense CNF-SAT to a uniform grid

`padDense w` maps any raw bitstring `w` (a dense CNF-SAT input) to `[]` when `decodeCNF w = []`,
and otherwise to `1^n 0 1^m 0 flatBits`, where `n = w.length / 2`, `m = (decodeCNF w).length`,
and `flatBits = paddedBits n (decodeCNF w)` has length `m * (2 * n)`.

`isPolyTime_padDense` proves `IsPolyTime padDense` via a 15-label stack machine embedded in
`Cslib.Complexity.Host.isPolyTime_reduction`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense

open Turing Function MetaMathlibExt MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.TM2Program
open Cslib.Complexity Cslib.Complexity.DenseSAT
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

/-! ### Pure specification and properties of `decodeCNF` -/

/- Stage-1 padded representation of a dense CNF-SAT bitstring. -/
def padDense (w : List Bool) : List Bool :=
  let φ := DenseSAT.decodeCNF w
  if φ.isEmpty then []
  else
    let n := w.length / 2
    List.replicate n true ++ false ::
      (List.replicate φ.length true ++ false :: paddedBits n φ)

private theorem decodeAux_clause_length_le (w : List Bool) (cur : Clause) :
    ∀ c ∈ DenseSAT.decodeAux w cur, c.length ≤ cur.length + w.length / 2 := by
  induction w, cur using DenseSAT.decodeAux.induct with
  | case1 r cur ih =>
    intro c hc
    simp only [DenseSAT.decodeAux, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · have := ih c hc
      simp only [List.length_nil, Nat.zero_add, List.length_cons] at this ⊢
      omega
  | case2 r cur ih =>
    intro c hc
    have := ih c hc
    simp only [List.length_cons] at this ⊢
    omega
  | case3 s r cur ih =>
    intro c hc
    have := ih c hc
    simp only [List.length_cons] at this ⊢
    omega
  | case4 w cur _ _ _ =>
    intro c hc
    simp [DenseSAT.decodeAux] at hc

theorem decodeCNF_clause_length_le (w : List Bool) :
    ∀ c ∈ DenseSAT.decodeCNF w, c.length ≤ w.length / 2 := by
  intro c hc
  simpa using decodeAux_clause_length_le w [] c hc

theorem decodeCNF_nonempty_length {w : List Bool} (h : (DenseSAT.decodeCNF w).isEmpty = false) :
    0 < (DenseSAT.decodeCNF w).length ∧ 0 < w.length / 2 := by
  have hne : DenseSAT.decodeCNF w ≠ [] := by
    intro he; simp [he] at h
  refine ⟨List.length_pos_iff.mpr hne, ?_⟩
  cases w with
  | nil => simp [DenseSAT.decodeCNF, DenseSAT.decodeAux] at hne
  | cons b₁ r =>
    cases r with
    | nil => simp [DenseSAT.decodeCNF, DenseSAT.decodeAux] at hne
    | cons b₂ r' => simp

/-! ### Two-bit pair alphabet and exact relation to `decodeCNF` -/

/- Two-bit symbol alphabet for dense CNF-SAT pairs. -/
inductive PairSym | end00 | none01 | pos10 | neg11
  deriving DecidableEq

/- Fintype instance for `PairSym`. -/
instance instFintypePairSym : Fintype PairSym where
  elems := ⟨↑[PairSym.end00, .none01, .pos10, .neg11], by decide⟩
  complete s := by cases s <;> decide

/- Decode two raw bits into a `PairSym` token. -/
def toPairSym : Bool → Bool → PairSym
  | false, false => .end00
  | false, true => .none01
  | true, false => .pos10
  | true, true => .neg11

/- Convert a raw bitstring to a list of `PairSym` tokens, dropping any trailing odd bit. -/
def toPairs : List Bool → List PairSym
  | b₁ :: b₂ :: r => toPairSym b₁ b₂ :: toPairs r
  | _ => []

theorem length_toPairs (w : List Bool) : (toPairs w).length = w.length / 2 := by
  induction w using toPairs.induct with
  | case1 b₁ b₂ r ih => simp [toPairs, ih]; omega
  | case2 w h =>
    cases w with
    | nil => rfl
    | cons b r =>
      cases r with
      | nil => simp [toPairs]
      | cons b₂ r' => exact absurd rfl (h b b₂ r')

/- Encode a single clause slot as a non-terminator `PairSym` token. -/
def slotSym : Option Bool → PairSym
  | none => .none01
  | some true => .pos10
  | some false => .neg11

/- Encode a dense clause as `PairSym` tokens terminated by `end00`. -/
def clausePairs (c : Clause) : List PairSym :=
  c.map slotSym ++ [.end00]

/- Encode a dense CNF formula as `PairSym` tokens. -/
def cnfPairs (φ : CNF) : List PairSym :=
  φ.flatMap clausePairs

/- Drop trailing non-`end00` tokens from a reversed `PairSym` stream. -/
def trimRev : List PairSym → List PairSym
  | [] => []
  | .end00 :: r => .end00 :: r
  | _ :: r => trimRev r

private theorem trimRev_append_end00 (ps qs : List PairSym) :
    trimRev (ps ++ .end00 :: qs) =
      if .end00 ∈ ps then trimRev ps ++ .end00 :: qs else .end00 :: qs := by
  induction ps with
  | nil => simp [trimRev]
  | cons s ps ih =>
    cases s with
    | end00 => simp [trimRev]
    | none01 | pos10 | neg11 =>
      simp only [List.cons_append, trimRev, List.mem_cons, reduceCtorEq, false_or]
      exact ih

private theorem trimRev_of_no_end00 {ps : List PairSym} (h : .end00 ∉ ps) : trimRev ps = [] := by
  induction ps with
  | nil => rfl
  | cons s ps ih =>
    cases s with
    | end00 => exact absurd (List.mem_cons_self ..) h
    | none01 | pos10 | neg11 =>
      exact ih (fun hm => h (List.mem_cons_of_mem _ hm))

private theorem slotSym_ne_end00 (s : Option Bool) : slotSym s ≠ .end00 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

private theorem trimRev_toPairs_aux (w : List Bool) (cur : Clause) :
    trimRev ((toPairs w).reverse ++ cur.map slotSym) =
      (cnfPairs (DenseSAT.decodeAux w cur)).reverse := by
  induction w, cur using DenseSAT.decodeAux.induct with
  | case1 r cur ih =>
    have hrev : (toPairs (false :: false :: r)).reverse ++ cur.map slotSym =
        (toPairs r).reverse ++ .end00 :: cur.map slotSym := by
      simp [toPairs, toPairSym]
    rw [hrev, trimRev_append_end00]
    have ihr : trimRev (toPairs r).reverse = (cnfPairs (DenseSAT.decodeAux r [])).reverse := by
      simpa using ih
    rw [DenseSAT.decodeAux, cnfPairs, List.flatMap_cons, List.reverse_append,
      clausePairs, List.reverse_append, List.reverse_singleton, List.singleton_append,
      ← List.map_reverse, List.reverse_reverse]
    change _ = (cnfPairs (DenseSAT.decodeAux r [])).reverse ++ PairSym.end00 :: cur.map slotSym
    rw [← ihr]
    by_cases hmem : .end00 ∈ (toPairs r).reverse
    · simp [hmem]
    · simp [hmem, trimRev_of_no_end00 hmem]
  | case2 r cur ih =>
    have hrev : (toPairs (false :: true :: r)).reverse ++ cur.map slotSym =
        (toPairs r).reverse ++ (none :: cur).map slotSym := by
      simp [toPairs, toPairSym, slotSym]
    rw [hrev, DenseSAT.decodeAux]
    exact ih
  | case3 s r cur ih =>
    have hsym : toPairSym true s = slotSym (some (!s)) := by cases s <;> rfl
    have hrev : (toPairs (true :: s :: r)).reverse ++ cur.map slotSym =
        (toPairs r).reverse ++ (some (!s) :: cur).map slotSym := by
      simp [toPairs, hsym]
    rw [hrev, DenseSAT.decodeAux]
    exact ih
  | case4 w cur h1 h2 h3 =>
    have hp : toPairs w = [] := by
      cases w with
      | nil => rfl
      | cons b₁ r =>
        cases r with
        | nil => simp [toPairs]
        | cons b₂ r' =>
          cases b₁ with
          | false =>
            cases b₂ with
            | false => exact absurd rfl (h1 r')
            | true => exact absurd rfl (h2 r')
          | true => exact absurd rfl (h3 b₂ r')
    have hno : .end00 ∉ cur.map slotSym := by
      intro h
      obtain ⟨s, -, hs⟩ := List.mem_map.mp h
      exact slotSym_ne_end00 s hs
    have hdec : DenseSAT.decodeAux w cur = [] := by
      cases w with
      | nil => rfl
      | cons b₁ r =>
        cases r with
        | nil => simp [DenseSAT.decodeAux]
        | cons b₂ r' =>
          cases b₁ with
          | false =>
            cases b₂ with
            | false => exact absurd rfl (h1 r')
            | true => exact absurd rfl (h2 r')
          | true => exact absurd rfl (h3 b₂ r')
    rw [hp, List.reverse_nil, List.nil_append, trimRev_of_no_end00 hno, hdec]
    rfl

theorem trimRev_toPairs (w : List Bool) :
    trimRev (toPairs w).reverse = (cnfPairs (DenseSAT.decodeCNF w)).reverse := by
  simpa [DenseSAT.decodeCNF] using trimRev_toPairs_aux w []

/-! ### Component TM2 machine for `padDense` -/

/- Stacks of the Stage-1 padding machine. -/
inductive K | X | P | Q | N | M | R | A | O
  deriving DecidableEq

/- Fintype instance for `K`. -/
instance instFintypeK : Fintype K where
  elems := ⟨↑[K.X, .P, .Q, .N, .M, .R, .A, .O], by decide⟩
  complete k := by cases k <;> decide

/- Stack alphabets of the Stage-1 padding machine. -/
@[reducible] def Γ : K → Type
  | .P | .Q => PairSym
  | _ => Bool

/- Fintype instance for `Γ`. -/
instance instFintypeΓ (k : K) : Fintype (Γ k) := by
  cases k <;> infer_instance

/- Labels of the Stage-1 padding machine. -/
inductive Lab
  | read1 | read2 (b₁ : Bool) | trim | revP | checkM
  | emitN | restN | emitM | clauseLoop
  | copyN | restN2 | slotLoop | padLoop | finish | done
  deriving DecidableEq

/- Fintype instance for `Lab`. -/
instance instFintypeLab : Fintype Lab where
  elems := ⟨↑[Lab.read1, .read2 false, .read2 true, .trim, .revP, .checkM,
    .emitN, .restN, .emitM, .clauseLoop,
    .copyN, .restN2, .slotLoop, .padLoop, .finish, .done], by decide⟩
  complete l := by
    cases l with
    | read2 b => cases b <;> decide
    | _ => decide

/- Program of the Stage-1 padding machine. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .read1 => .peek .X (fun _ o => o.isSome) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .branch id
        (.goto fun _ => .read2 true) (.goto fun _ => .read2 false))
      (.goto fun _ => .trim)
  | .read2 b₁ => .peek .X (fun _ o => o.isSome) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .branch id
        (.push .P (fun _ => toPairSym b₁ true) <|
          .push .N (fun _ => true) (.goto fun _ => .read1))
        (.push .P (fun _ => toPairSym b₁ false) <|
          .push .N (fun _ => true) (.goto fun _ => .read1)))
      (.goto fun _ => .trim)
  | .trim => .peek .P (fun _ o =>
        match o with | none => false | some .end00 => false | _ => true) <|
      .branch id
        (.pop .P (fun s _ => s) (.goto fun _ => .trim))
        (.goto fun _ => .revP)
  | .revP => .peek .P (fun _ o => o.isSome) <| .branch id
      (.peek .P (fun _ o => decide (o = some .end00)) <| .branch id
        (.pop .P (fun s _ => s) <| .push .Q (fun _ => .end00) <|
          .push .M (fun _ => true) (.goto fun _ => .revP))
        (.peek .P (fun _ o => decide (o = some .none01)) <| .branch id
          (.pop .P (fun s _ => s) <| .push .Q (fun _ => .none01) (.goto fun _ => .revP))
          (.peek .P (fun _ o => decide (o = some .pos10)) <| .branch id
            (.pop .P (fun s _ => s) <| .push .Q (fun _ => .pos10) (.goto fun _ => .revP))
            (.pop .P (fun s _ => s) <| .push .Q (fun _ => .neg11) (.goto fun _ => .revP)))))
      (.goto fun _ => .checkM)
  | .checkM => .peek .M (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .emitN) (.goto fun _ => .done)
  | .emitN => .pop .N (fun _ o => o.isSome) <| .branch id
      (.push .R (fun _ => true) <| .push .A (fun _ => true) (.goto fun _ => .emitN))
      (.push .A (fun _ => false) (.goto fun _ => .restN))
  | .restN => xfer .R [⟨.N, true⟩] .restN .emitM
  | .emitM => .pop .M (fun _ o => o.isSome) <| .branch id
      (.push .A (fun _ => true) (.goto fun _ => .emitM))
      (.push .A (fun _ => false) (.goto fun _ => .clauseLoop))
  | .clauseLoop => .peek .Q (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .copyN) (.goto fun _ => .finish)
  | .copyN => xfer .N [⟨.R, true⟩, ⟨.M, true⟩] .copyN .restN2
  | .restN2 => xfer .M [⟨.N, true⟩] .restN2 .slotLoop
  | .slotLoop => .peek .Q (fun _ o => decide (o = some .end00)) <| .branch id
      (.pop .Q (fun s _ => s) (.goto fun _ => .padLoop))
      (.peek .Q (fun _ o => decide (o = some .none01)) <| .branch id
        (.pop .Q (fun s _ => s) <| .pop .R (fun s _ => s) <|
          .push .A (fun _ => false) <| .push .A (fun _ => false) (.goto fun _ => .slotLoop))
        (.peek .Q (fun _ o => decide (o = some .pos10)) <| .branch id
          (.pop .Q (fun s _ => s) <| .pop .R (fun s _ => s) <|
            .push .A (fun _ => true) <| .push .A (fun _ => false) (.goto fun _ => .slotLoop))
          (.pop .Q (fun s _ => s) <| .pop .R (fun s _ => s) <|
            .push .A (fun _ => false) <| .push .A (fun _ => true) (.goto fun _ => .slotLoop))))
  | .padLoop => .pop .R (fun _ o => o.isSome) <| .branch id
      (.push .A (fun _ => false) <| .push .A (fun _ => false) (.goto fun _ => .padLoop))
      (.goto fun _ => .clauseLoop)
  | .finish => moveB .A .O some id .finish .done
  | .done => .halt

/- Explicit stack layout of the Stage-1 padding machine. -/
def st (x : List Bool) (p q : List PairSym) (n m r : ℕ) (a o : List Bool) : ∀ k, List (Γ k)
  | .X => x
  | .P => p
  | .Q => q
  | .N => cnt true n
  | .M => cnt true m
  | .R => cnt true r
  | .A => a
  | .O => o

private theorem run_read (w : List Bool) : ∀ (p : List PairSym) (n : ℕ) (v : Bool),
    ∃ v', Run prog (w.length + 1) ⟨some .read1, v, st w p [] n 0 0 [] []⟩
      ⟨some .trim, v', st [] ((toPairs w).reverse ++ p) [] (n + (toPairs w).length) 0 0 [] []⟩ := by
  induction w using toPairs.induct with
  | case1 b₁ b₂ r ih =>
    intro p n v
    have h1 : Run prog 1 ⟨some .read1, v, st (b₁ :: b₂ :: r) p [] n 0 0 [] []⟩
        ⟨some (.read2 b₁), b₁, st (b₂ :: r) p [] n 0 0 [] []⟩ := by
      refine Run.single ?_
      cases b₁ <;>
        (simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, Bool.cond_false, Option.getD_some, List.tail_cons]
         congr 1; funext k; cases k <;> rfl)
    have h2 : Run prog 1 ⟨some (.read2 b₁), b₁, st (b₂ :: r) p [] n 0 0 [] []⟩
        ⟨some .read1, b₂, st r (toPairSym b₁ b₂ :: p) [] (n + 1) 0 0 [] []⟩ := by
      refine Run.single ?_
      cases b₂ <;>
        (simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, Bool.cond_false, Option.getD_some, List.tail_cons]
         congr 1; funext k; cases k <;> simp [st, cnt_succ])
    obtain ⟨v', hr⟩ := ih (toPairSym b₁ b₂ :: p) (n + 1) b₂
    have hcfg : (⟨some .trim, v',
          st [] ((toPairs r).reverse ++ toPairSym b₁ b₂ :: p) []
            (n + 1 + (toPairs r).length) 0 0 [] []⟩ : TM2.Cfg Γ Lab Bool) =
        ⟨some .trim, v',
          st [] ((toPairs (b₁ :: b₂ :: r)).reverse ++ p) []
            (n + (toPairs (b₁ :: b₂ :: r)).length) 0 0 [] []⟩ := by
      simp [toPairs, List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm]
    exact ⟨v', hcfg ▸ ((h1.trans h2).trans hr).of_eq (by simp; omega)⟩
  | case2 w h =>
    intro p n v
    cases w with
    | nil =>
      refine ⟨false, Run.single ?_⟩
      simp [prog, TM2.stepAux, st, toPairs]
    | cons b₁ r =>
      cases r with
      | nil =>
        have h1 : Run prog 1 ⟨some .read1, v, st [b₁] p [] n 0 0 [] []⟩
            ⟨some (.read2 b₁), b₁, st [] p [] n 0 0 [] []⟩ := by
          refine Run.single ?_
          cases b₁ <;>
            (simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
              Bool.cond_true, Bool.cond_false, Option.getD_some, List.tail_cons]
             congr 1; funext k; cases k <;> rfl)
        have h2 : Run prog 1 ⟨some (.read2 b₁), b₁, st [] p [] n 0 0 [] []⟩
            ⟨some .trim, false, st [] p [] n 0 0 [] []⟩ := by
          refine Run.single ?_
          simp [prog, TM2.stepAux, st]
        have hcfg : (⟨some .trim, false, st [] p [] n 0 0 [] []⟩ : TM2.Cfg Γ Lab Bool) =
            ⟨some .trim, false,
              st [] ((toPairs [b₁]).reverse ++ p) [] (n + (toPairs [b₁]).length) 0 0 [] []⟩ := by
          simp [toPairs]
        exact ⟨false, hcfg ▸ (h1.trans h2).of_eq (by simp)⟩
      | cons b₂ r' => exact absurd rfl (h b₁ b₂ r')

private theorem run_trim (p : List PairSym) (n : ℕ) (v : Bool) :
    ∃ t v', t ≤ p.length + 1 ∧
      Run prog t ⟨some .trim, v, st [] p [] n 0 0 [] []⟩
        ⟨some .revP, v', st [] (trimRev p) [] n 0 0 [] []⟩ := by
  induction p generalizing v with
  | nil =>
    exact ⟨1, false, by omega, Run.single (by simp [prog, TM2.stepAux, st, trimRev])⟩
  | cons s p ih =>
    cases s with
    | end00 =>
      exact ⟨1, false, by omega, Run.single (by simp [prog, TM2.stepAux, st, trimRev])⟩
    | none01 =>
      have h1 : Run prog 1 ⟨some .trim, v, st [] (.none01 :: p) [] n 0 0 [] []⟩
          ⟨some .trim, true, st [] p [] n 0 0 [] []⟩ := by
        refine Run.single ?_
        simp only [prog, TM2.stepAux, st, List.head?_cons, id_eq, Bool.cond_true, List.tail_cons]
        congr 1; funext k; cases k <;> rfl
      obtain ⟨t, v', ht, hr⟩ := ih true
      exact ⟨1 + t, v', by simp; omega, h1.trans hr⟩
    | pos10 =>
      have h1 : Run prog 1 ⟨some .trim, v, st [] (.pos10 :: p) [] n 0 0 [] []⟩
          ⟨some .trim, true, st [] p [] n 0 0 [] []⟩ := by
        refine Run.single ?_
        simp only [prog, TM2.stepAux, st, List.head?_cons, id_eq, Bool.cond_true, List.tail_cons]
        congr 1; funext k; cases k <;> rfl
      obtain ⟨t, v', ht, hr⟩ := ih true
      exact ⟨1 + t, v', by simp; omega, h1.trans hr⟩
    | neg11 =>
      have h1 : Run prog 1 ⟨some .trim, v, st [] (.neg11 :: p) [] n 0 0 [] []⟩
          ⟨some .trim, true, st [] p [] n 0 0 [] []⟩ := by
        refine Run.single ?_
        simp only [prog, TM2.stepAux, st, List.head?_cons, id_eq, Bool.cond_true, List.tail_cons]
        congr 1; funext k; cases k <;> rfl
      obtain ⟨t, v', ht, hr⟩ := ih true
      exact ⟨1 + t, v', by simp; omega, h1.trans hr⟩

private theorem count_end00_cnfPairs (φ : CNF) : (cnfPairs φ).count .end00 = φ.length := by
  have hcl : ∀ c : Clause, (clausePairs c).count .end00 = 1 := by
    intro c
    rw [clausePairs, List.count_append]
    have h0 : (c.map slotSym).count .end00 = 0 :=
      List.count_eq_zero.mpr (by
        intro h
        obtain ⟨s, -, hs⟩ := List.mem_map.mp h
        exact slotSym_ne_end00 s hs)
    simp [h0]
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    rw [cnfPairs, List.flatMap_cons, List.count_append, hcl]
    change 1 + (cnfPairs φ).count .end00 = (c :: φ).length
    rw [ih]
    simp; omega

private theorem run_revP (p : List PairSym) : ∀ (q : List PairSym) (n m : ℕ) (v : Bool),
    ∃ v', Run prog (p.length + 1) ⟨some .revP, v, st [] p q n m 0 [] []⟩
      ⟨some .checkM, v', st [] [] (p.reverse ++ q) n (m + p.count .end00) 0 [] []⟩ := by
  induction p with
  | nil =>
    intro q n m v
    refine ⟨false, Run.single ?_⟩
    simp [prog, TM2.stepAux, st]
  | cons s p ih =>
    intro q n m v
    have hstep : ∃ v₁, Run prog 1 ⟨some .revP, v, st [] (s :: p) q n m 0 [] []⟩
        ⟨some .revP, v₁, st [] p (s :: q) n (m + if s = .end00 then 1 else 0) 0 [] []⟩ := by
      cases s with
      | end00 =>
        refine ⟨true, Run.single ?_⟩
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some,
          Option.some.injEq, decide_true, id_eq, Bool.cond_true, List.tail_cons, ↓reduceIte]
        congr 1; funext k; cases k <;> simp [st, cnt_succ]
      | none01 =>
        refine ⟨true, Run.single ?_⟩
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some,
          Option.some.injEq, reduceCtorEq, decide_false, decide_true, id_eq, Bool.cond_true,
          Bool.cond_false, List.tail_cons, ↓reduceIte, Nat.add_zero]
        congr 1; funext k; cases k <;> simp [st]
      | pos10 =>
        refine ⟨true, Run.single ?_⟩
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some,
          Option.some.injEq, reduceCtorEq, decide_false, decide_true, id_eq, Bool.cond_true,
          Bool.cond_false, List.tail_cons, ↓reduceIte, Nat.add_zero]
        congr 1; funext k; cases k <;> simp [st]
      | neg11 =>
        refine ⟨false, Run.single ?_⟩
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some,
          Option.some.injEq, reduceCtorEq, decide_false, id_eq, Bool.cond_true,
          Bool.cond_false, List.tail_cons, ↓reduceIte, Nat.add_zero]
        congr 1; funext k; cases k <;> simp [st]
    obtain ⟨v₁, h1⟩ := hstep
    obtain ⟨v', hr⟩ := ih (s :: q) n (m + if s = .end00 then 1 else 0) v₁
    have hcfg : (⟨some .checkM, v',
          st [] [] (p.reverse ++ s :: q) n
            ((m + if s = .end00 then 1 else 0) + p.count .end00) 0 [] []⟩ :
        TM2.Cfg Γ Lab Bool) =
        ⟨some .checkM, v',
          st [] [] ((s :: p).reverse ++ q) n (m + (s :: p).count .end00) 0 [] []⟩ := by
      cases s <;> simp [List.reverse_cons, List.append_assoc, Nat.add_right_comm, Nat.add_assoc]
    exact ⟨v', hcfg ▸ (h1.trans hr).of_eq (by simp; omega)⟩

private theorem run_emitN (q : List PairSym) (n m : ℕ) : ∀ (r : ℕ) (a : List Bool) (v : Bool),
    Run prog (n + 1) ⟨some .emitN, v, st [] [] q n m r a []⟩
      ⟨some .restN, false, st [] [] q 0 m (r + n) (false :: List.replicate n true ++ a) []⟩ := by
  induction n with
  | zero =>
    intro r a v
    refine Run.single ?_
    simp only [prog, TM2.stepAux, st, cnt_zero, List.head?_nil, Option.isSome_none,
      id_eq, Bool.cond_false, List.tail_nil, Nat.add_zero, List.cons_append, List.nil_append]
    congr 1; funext k; cases k <;> rfl
  | succ n ih =>
    intro r a v
    have h1 : Run prog 1 ⟨some .emitN, v, st [] [] q (n + 1) m r a []⟩
        ⟨some .emitN, true, st [] [] q n m (r + 1) (true :: a) []⟩ := by
      refine Run.single ?_
      simp only [prog, TM2.stepAux, st, cnt_succ, List.head?_cons, Option.isSome_some,
        id_eq, Bool.cond_true, List.tail_cons]
      congr 1; funext k; cases k <;> simp [st, cnt_succ]
    have hrep : false :: List.replicate n true ++ true :: a =
        false :: List.replicate (n + 1) true ++ a := by
      simp [List.replicate_succ']
    have hcfg : (⟨some .restN, false,
          st [] [] q 0 m (r + 1 + n) (false :: List.replicate n true ++ true :: a) []⟩ :
        TM2.Cfg Γ Lab Bool) =
        ⟨some .restN, false,
          st [] [] q 0 m (r + (n + 1)) (false :: List.replicate (n + 1) true ++ a) []⟩ := by
      rw [hrep, show r + 1 + n = r + (n + 1) by omega]
    exact hcfg ▸ (h1.trans (ih (r + 1) (true :: a) true)).of_eq (by omega)

private theorem run_emitM (q : List PairSym) (n m : ℕ) : ∀ (a : List Bool) (v : Bool),
    Run prog (m + 1) ⟨some .emitM, v, st [] [] q n m 0 a []⟩
      ⟨some .clauseLoop, false, st [] [] q n 0 0 (false :: List.replicate m true ++ a) []⟩ := by
  induction m with
  | zero =>
    intro a v
    refine Run.single ?_
    simp only [prog, TM2.stepAux, st, cnt_zero, List.head?_nil, Option.isSome_none,
      id_eq, Bool.cond_false, List.tail_nil, List.cons_append, List.nil_append]
    congr 1; funext k; cases k <;> rfl
  | succ m ih =>
    intro a v
    have h1 : Run prog 1 ⟨some .emitM, v, st [] [] q n (m + 1) 0 a []⟩
        ⟨some .emitM, true, st [] [] q n m 0 (true :: a) []⟩ := by
      refine Run.single ?_
      simp only [prog, TM2.stepAux, st, cnt_succ, List.head?_cons, Option.isSome_some,
        id_eq, Bool.cond_true, List.tail_cons]
      congr 1; funext k; cases k <;> simp [st]
    have hrep : false :: List.replicate m true ++ true :: a =
        false :: List.replicate (m + 1) true ++ a := by
      simp [List.replicate_succ']
    have hcfg : (⟨some .clauseLoop, false,
          st [] [] q n 0 0 (false :: List.replicate m true ++ true :: a) []⟩ :
        TM2.Cfg Γ Lab Bool) =
        ⟨some .clauseLoop, false,
          st [] [] q n 0 0 (false :: List.replicate (m + 1) true ++ a) []⟩ := by
      rw [hrep]
    exact hcfg ▸ (h1.trans (ih (true :: a) true)).of_eq (by omega)

private theorem run_slotLoop (c : Clause) :
    ∀ (rest : List PairSym) (n r : ℕ), c.length ≤ r → ∀ (a : List Bool) (v : Bool),
    ∃ v', Run prog (c.length + 1)
      ⟨some .slotLoop, v, st [] [] (clausePairs c ++ rest) n 0 r a []⟩
      ⟨some .padLoop, v',
        st [] [] rest n 0 (r - c.length) ((c.flatMap slotBits).reverse ++ a) []⟩ := by
  induction c with
  | nil =>
    intro rest n r _ a v
    refine ⟨true, Run.single ?_⟩
    simp only [prog, TM2.stepAux, st, clausePairs, List.map_nil, List.nil_append,
      List.cons_append, List.head?_cons, Option.some.injEq, decide_true, id_eq, Bool.cond_true,
      List.tail_cons, List.length_nil, Nat.sub_zero, List.flatMap_nil, List.reverse_nil]
    congr 1; funext k; cases k <;> rfl
  | cons s c ih =>
    intro rest n r hc a v
    have hr_pos : 1 ≤ r := by simp at hc; omega
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have h1 : ∃ v₁, Run prog 1
        ⟨some .slotLoop, v, st [] [] (clausePairs (s :: c) ++ rest) n 0 (r' + 1) a []⟩
        ⟨some .slotLoop, v₁,
          st [] [] (clausePairs c ++ rest) n 0 r' ((slotBits s).reverse ++ a) []⟩ := by
      cases s with
      | none =>
        refine ⟨true, Run.single ?_⟩
        simp only [prog, TM2.stepAux, st, clausePairs, slotSym, slotBits, List.map_cons,
          List.cons_append, List.head?_cons, Option.some.injEq, reduceCtorEq, decide_false,
          decide_true, id_eq, Bool.cond_false, Bool.cond_true, List.tail_cons,
          List.reverse_cons, List.reverse_nil, List.nil_append]
        congr 1; funext k; cases k <;> rfl
      | some b =>
        cases b with
        | true =>
          refine ⟨true, Run.single ?_⟩
          simp only [prog, TM2.stepAux, st, clausePairs, slotSym, slotBits, List.map_cons,
            List.cons_append, List.head?_cons, Option.some.injEq, reduceCtorEq, decide_false,
            decide_true, id_eq, Bool.cond_false, Bool.cond_true, List.tail_cons,
            List.reverse_cons, List.reverse_nil, List.nil_append]
          congr 1; funext k; cases k <;> rfl
        | false =>
          refine ⟨false, Run.single ?_⟩
          simp only [prog, TM2.stepAux, st, clausePairs, slotSym, slotBits, List.map_cons,
            List.cons_append, List.head?_cons, Option.some.injEq, reduceCtorEq, decide_false,
            id_eq, Bool.cond_false, List.tail_cons, List.reverse_cons, List.reverse_nil,
            List.nil_append]
          congr 1; funext k; cases k <;> rfl
    obtain ⟨v₁, hs1⟩ := h1
    obtain ⟨v', hs2⟩ := ih rest n r' (by simp at hc; omega) ((slotBits s).reverse ++ a) v₁
    have hcfg : (⟨some .padLoop, v',
          st [] [] rest n 0 (r' - c.length) ((c.flatMap slotBits).reverse ++
            ((slotBits s).reverse ++ a)) []⟩ : TM2.Cfg Γ Lab Bool) =
        ⟨some .padLoop, v',
          st [] [] rest n 0 (r' + 1 - (s :: c).length)
            (((s :: c).flatMap slotBits).reverse ++ a) []⟩ := by
      simp [List.flatMap_cons, List.reverse_append, List.append_assoc, Nat.succ_sub_succ_eq_sub]
    exact ⟨v', hcfg ▸ (hs1.trans hs2).of_eq (by simp; omega)⟩

private theorem run_padLoop (rest : List PairSym) (n r : ℕ) : ∀ (a : List Bool) (v : Bool),
    Run prog (r + 1) ⟨some .padLoop, v, st [] [] rest n 0 r a []⟩
      ⟨some .clauseLoop, false, st [] [] rest n 0 0 (List.replicate (2 * r) false ++ a) []⟩ := by
  induction r with
  | zero =>
    intro a v
    refine Run.single ?_
    simp [prog, TM2.stepAux, st]
  | succ r ih =>
    intro a v
    have h1 : Run prog 1 ⟨some .padLoop, v, st [] [] rest n 0 (r + 1) a []⟩
        ⟨some .padLoop, true, st [] [] rest n 0 r (false :: false :: a) []⟩ := by
      refine Run.single ?_
      simp only [prog, TM2.stepAux, st, cnt_succ, List.head?_cons, Option.isSome_some,
        id_eq, Bool.cond_true, List.tail_cons]
      congr 1; funext k; cases k <;> rfl
    have hrep : List.replicate (2 * r) false ++ false :: false :: a =
        List.replicate (2 * (r + 1)) false ++ a := by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, List.replicate_add]
      simp [List.append_assoc]
    have hcfg : (⟨some .clauseLoop, false,
          st [] [] rest n 0 0 (List.replicate (2 * r) false ++ false :: false :: a) []⟩ :
        TM2.Cfg Γ Lab Bool) =
        ⟨some .clauseLoop, false,
          st [] [] rest n 0 0 (List.replicate (2 * (r + 1)) false ++ a) []⟩ := by
      rw [hrep]
    exact hcfg ▸ (h1.trans (ih (false :: false :: a) true)).of_eq (by omega)

private theorem run_clauseLoop (φ : CNF) (n : ℕ) (hφ : ∀ c ∈ φ, c.length ≤ n) :
    ∀ (a : List Bool) (v : Bool),
    ∃ t v', t ≤ φ.length * (3 * n + 5) + 1 ∧
      Run prog t ⟨some .clauseLoop, v, st [] [] (cnfPairs φ) n 0 0 a []⟩
        ⟨some .finish, v', st [] [] [] n 0 0 ((paddedBits n φ).reverse ++ a) []⟩ := by
  induction φ with
  | nil =>
    intro a v
    exact ⟨1, false, by omega, Run.single (by simp [prog, TM2.stepAux, st, cnfPairs, paddedBits])⟩
  | cons c φ ih =>
    intro a v
    have hc : c.length ≤ n := hφ c (List.mem_cons_self ..)
    have hne : (cnfPairs (c :: φ)).head?.isSome = true := by
      rw [cnfPairs, List.flatMap_cons, clausePairs]
      cases c <;> simp
    have h0 : Run prog 1 ⟨some .clauseLoop, v, st [] [] (cnfPairs (c :: φ)) n 0 0 a []⟩
        ⟨some .copyN, true, st [] [] (cnfPairs (c :: φ)) n 0 0 a []⟩ := by
      refine Run.single ?_
      simp [prog, TM2.stepAux, st, hne]
    have hcopy : Run prog (n + 1) ⟨some .copyN, true, st [] [] (cnfPairs (c :: φ)) n 0 0 a []⟩
        ⟨some .restN2, false, st [] [] (cnfPairs (c :: φ)) 0 n n a []⟩ := by
      have hx := xfer_run (M := prog) (self := .copyN) (next := .restN2) (k := K.N)
        (ps := [⟨K.R, true⟩, ⟨K.M, true⟩]) rfl (by simp [List.NodupKeys]) (by decide) true n true
        (st [] [] (cnfPairs (c :: φ)) n 0 0 a []) rfl
      have hcfg : (⟨some .restN2, Flag.tag false,
            addU [⟨K.R, true⟩, ⟨K.M, true⟩] n
              (update (st [] [] (cnfPairs (c :: φ)) n 0 0 a []) K.N [])⟩ : TM2.Cfg Γ Lab Bool) =
          ⟨some .restN2, false, st [] [] (cnfPairs (c :: φ)) 0 n n a []⟩ := by
        congr 1; funext k; cases k <;> simp [st, addU]
      exact hcfg ▸ hx
    have hrest : Run prog (n + 1) ⟨some .restN2, false, st [] [] (cnfPairs (c :: φ)) 0 n n a []⟩
        ⟨some .slotLoop, false, st [] [] (clausePairs c ++ cnfPairs φ) n 0 n a []⟩ := by
      have hx := xfer_run (M := prog) (self := .restN2) (next := .slotLoop) (k := K.M)
        (ps := [⟨K.N, true⟩]) rfl (by simp [List.NodupKeys]) (by decide) true n false
        (st [] [] (cnfPairs (c :: φ)) 0 n n a []) rfl
      have hcfg : (⟨some .slotLoop, Flag.tag false,
            addU [⟨K.N, true⟩] n
              (update (st [] [] (cnfPairs (c :: φ)) 0 n n a []) K.M [])⟩ : TM2.Cfg Γ Lab Bool) =
          ⟨some .slotLoop, false, st [] [] (clausePairs c ++ cnfPairs φ) n 0 n a []⟩ := by
        congr 1; funext k; cases k <;> simp [st, addU, cnfPairs]
      exact hcfg ▸ hx
    obtain ⟨v1, hslot⟩ := run_slotLoop c (cnfPairs φ) n n hc a false
    have hpad := run_padLoop (cnfPairs φ) n (n - c.length) ((c.flatMap slotBits).reverse ++ a) v1
    have hpad_eq : List.replicate (2 * (n - c.length)) false ++
        ((c.flatMap slotBits).reverse ++ a) = (padClause n c).reverse ++ a := by
      simp [padClause, List.reverse_append, List.append_assoc]
    rw [hpad_eq] at hpad
    obtain ⟨t', v', ht', hrec⟩ := ih (fun d hd => hφ d (List.mem_cons_of_mem _ hd))
      ((padClause n c).reverse ++ a) false
    have hcfg : (⟨some .finish, v',
          st [] [] [] n 0 0 ((paddedBits n φ).reverse ++ ((padClause n c).reverse ++ a)) []⟩ :
        TM2.Cfg Γ Lab Bool) =
        ⟨some .finish, v', st [] [] [] n 0 0 ((paddedBits n (c :: φ)).reverse ++ a) []⟩ := by
      simp [paddedBits, List.flatMap_cons, List.reverse_append, List.append_assoc]
    refine ⟨1 + (n + 1) + (n + 1) + (c.length + 1) + ((n - c.length) + 1) + t', v', ?_, ?_⟩
    · simp only [List.length_cons]
      have hsum : c.length + (n - c.length) = n := Nat.add_sub_of_le hc
      nlinarith
    · exact hcfg ▸ (((((h0.trans hcopy).trans hrest).trans hslot).trans hpad).trans hrec)

/- The Stage-1 padding machine as a `Host.Comp`. -/
abbrev comp : Host.Comp where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  ks := [.X, .P, .Q, .N, .M, .R, .A, .O]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

/- `padDense` is computable in polynomial time. -/
theorem isPolyTime_padDense : IsPolyTime padDense := by
  refine Host.isPolyTime_reduction (c := comp) (cX := K.X) (cO := K.O) (gX := id)
    (start := Lab.read1) (done := Lab.done) (Equiv.refl Bool) padDense
    (Polynomial.C 12 * (Polynomial.X + 1) ^ 2 + Polynomial.C 20) rfl fun w => ?_
  have hinit : update (fun k : K => ([] : List (Γ k))) K.X (w.map id) =
      st w [] [] 0 0 0 [] [] := by
    funext k; cases k <;> simp [st]
  rw [hinit]
  set φ := DenseSAT.decodeCNF w
  set n := w.length / 2
  obtain ⟨v1, hread⟩ := run_read w [] 0 false
  rw [List.append_nil, Nat.zero_add, length_toPairs] at hread
  obtain ⟨t2, v2, ht2, htrim⟩ := run_trim (toPairs w).reverse n v1
  rw [trimRev_toPairs] at htrim
  obtain ⟨v3, hrev⟩ := run_revP (cnfPairs φ).reverse [] n 0 v2
  rw [List.reverse_reverse, List.append_nil, Nat.zero_add, List.count_reverse,
    count_end00_cnfPairs] at hrev
  have hplen : (cnfPairs φ).length ≤ w.length := by
    have h1 : (trimRev (toPairs w).reverse).length ≤ (toPairs w).reverse.length := by
      clear htrim hrev
      induction (toPairs w).reverse with
      | nil => simp [trimRev]
      | cons s ps ih =>
        cases s with
        | end00 => simp [trimRev]
        | none01 | pos10 | neg11 => simp [trimRev]; omega
    rw [trimRev_toPairs, List.length_reverse, List.length_reverse, length_toPairs] at h1
    change (cnfPairs φ).length ≤ w.length / 2 at h1
    omega
  have hmlen : φ.length ≤ w.length :=
    (count_end00_cnfPairs φ ▸ List.count_le_length).trans hplen
  by_cases hempty : φ.isEmpty = true
  · have hφ0 : φ = [] := List.isEmpty_iff.mp hempty
    have hcheck : Run prog 1 ⟨some .checkM, v3, st [] [] (cnfPairs φ) n φ.length 0 [] []⟩
        ⟨some .done, false, st [] [] (cnfPairs φ) n φ.length 0 [] []⟩ := by
      refine Run.single ?_
      simp [prog, TM2.stepAux, st, hφ0]
    refine ⟨false, st [] [] (cnfPairs φ) n φ.length 0 [] [],
      (((hread.trans htrim).trans hrev).trans hcheck).le ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, List.length_reverse, length_toPairs] at ht2 ⊢
      have hdiv : w.length / 2 ≤ w.length := Nat.div_le_self w.length 2
      nlinarith
    · simp [padDense, φ, hempty, st]
  · have hne : φ.isEmpty = false := Bool.eq_false_iff.mpr hempty
    have hmpos : 0 < φ.length := (decodeCNF_nonempty_length hne).1
    obtain ⟨m', hm'⟩ : ∃ m', φ.length = m' + 1 := ⟨φ.length - 1, by omega⟩
    have hcheck : Run prog 1 ⟨some .checkM, v3, st [] [] (cnfPairs φ) n φ.length 0 [] []⟩
        ⟨some .emitN, true, st [] [] (cnfPairs φ) n φ.length 0 [] []⟩ := by
      refine Run.single ?_
      simp [prog, TM2.stepAux, st, hm', cnt_succ]
    have hemitN := run_emitN (cnfPairs φ) n φ.length 0 [] true
    rw [Nat.zero_add, List.append_nil] at hemitN
    have hrestN : Run prog (n + 1)
        ⟨some .restN, false, st [] [] (cnfPairs φ) 0 φ.length n
          (false :: List.replicate n true) []⟩
        ⟨some .emitM, false, st [] [] (cnfPairs φ) n φ.length 0
          (false :: List.replicate n true) []⟩ := by
      have hx := xfer_run (M := prog) (self := .restN) (next := .emitM) (k := K.R)
        (ps := [⟨K.N, true⟩]) rfl (by simp [List.NodupKeys]) (by decide) true n false
        (st [] [] (cnfPairs φ) 0 φ.length n (false :: List.replicate n true) []) rfl
      have hcfg : (⟨some .emitM, Flag.tag false,
            addU [⟨K.N, true⟩] n (update (st [] [] (cnfPairs φ) 0 φ.length n
              (false :: List.replicate n true) []) K.R [])⟩ : TM2.Cfg Γ Lab Bool) =
          ⟨some .emitM, false, st [] [] (cnfPairs φ) n φ.length 0
            (false :: List.replicate n true) []⟩ := by
        congr 1; funext k; cases k <;> simp [st, addU]
      exact hcfg ▸ hx
    have hemitM := run_emitM (cnfPairs φ) n φ.length (false :: List.replicate n true) false
    obtain ⟨tc, vc, htc, hcl⟩ :=
      run_clauseLoop φ n (decodeCNF_clause_length_le w)
        (false :: List.replicate φ.length true ++ (false :: List.replicate n true)) false
    let acc := (paddedBits n φ).reverse ++
      (false :: List.replicate φ.length true ++ (false :: List.replicate n true))
    have hacc_rev : acc.reverse = padDense w := by
      simp [acc, padDense, φ, n, hne, List.reverse_append, List.append_assoc]
    obtain ⟨vf, Sf, hfin, -, hO, -⟩ := moveB_run (M := prog) (self := .finish) (next := .done)
      (a := K.A) (b := K.O) (d := some) (g := id) rfl (by decide) acc acc [] vc
      (st [] [] [] n 0 0 acc []) (by simp [st]) rfl rfl
    have hacc_len : acc.length ≤ 2 * φ.length * n + φ.length + n + 2 := by
      have hpb : (paddedBits n φ).length = φ.length * (2 * n) := by
        rw [paddedBits, List.length_flatMap]
        have hmap : (φ.map fun c => (padClause n c).length) = List.replicate φ.length (2 * n) := by
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          have hi' : i < φ.length := by simpa using hi
          simp only [List.getElem_map, List.getElem_replicate]
          exact length_padClause (decodeCNF_clause_length_le w _ (List.getElem_mem hi'))
        rw [hmap, List.sum_replicate, smul_eq_mul]
      simp only [acc, List.length_append, List.length_reverse, List.length_cons,
        List.length_replicate, hpb]
      ring_nf; omega
    refine ⟨vf, Sf,
      (((((((hread.trans htrim).trans hrev).trans hcheck).trans hemitN).trans hrestN).trans
        hemitM).trans hcl).trans hfin |>.le ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, List.length_reverse, length_toPairs] at ht2 ⊢
      have hdiv : w.length / 2 ≤ w.length := Nat.div_le_self w.length 2
      have hnle : n ≤ w.length := hdiv
      have hprod : φ.length * n ≤ w.length * w.length := Nat.mul_le_mul hmlen hnle
      nlinarith
    · simpa [st, hacc_rev] using hO

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
